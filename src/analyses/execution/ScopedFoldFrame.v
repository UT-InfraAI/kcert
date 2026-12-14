(** * A local frame for a serial fold inside an output iteration.
    The anchor saves the enclosing output continuation. Local facts remain
    valid through nested branches and loops until the anchor returns. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence AccessEvents Trace.
From Kcert.Analyses Require Import execution.StructuredBindingFrame execution.StructuredControlFrame readonly.ReadonlyRegion mapping.OutputFoldAccess.
Import ListNotations.
Open Scope Z_scope.

Inductive scoped_fold_continuation root (P:runtime_environment->Prop) expected types following boundary : thread_continuation->Prop :=
  | ScopedFoldAnchor : forall loop,
      loop_region loop=root -> resume_exit (loop_parent loop)=expected -> resume_types (loop_parent loop)=types ->
      resume_region (loop_parent loop)=following -> P (resume_environment (loop_parent loop)) ->
      scoped_fold_continuation root P expected types following boundary (ResumeLoop loop boundary)
  | ScopedFoldBranch : forall parent rest,
      structured_region_part (resume_region parent) root -> P (resume_environment parent) ->
      scoped_fold_continuation root P expected types following boundary rest ->
      scoped_fold_continuation root P expected types following boundary (ResumeBranch parent rest)
  | ScopedFoldLoop : forall loop rest,
      structured_region_part (loop_region loop) root -> structured_region_part (resume_region (loop_parent loop)) root ->
      P (resume_environment (loop_parent loop)) -> scoped_fold_continuation root P expected types following boundary rest ->
      scoped_fold_continuation root P expected types following boundary (ResumeLoop loop rest).
Inductive scoped_fold_active root P expected types following boundary : thread_control->Prop :=
  | ScopedFoldRunning : forall kind carried region env continuation,
      structured_region_part region root -> P env -> scoped_fold_continuation root P expected types following boundary continuation ->
      scoped_fold_active root P expected types following boundary (ThreadRunning kind carried region env continuation).
Inductive scoped_fold_result root P expected types following boundary : thread_control->Prop :=
  | ScopedFoldStillActive : forall control,scoped_fold_active root P expected types following boundary control ->
      scoped_fold_result root P expected types following boundary control
  | ScopedFoldReturned : forall env,P env ->
      scoped_fold_result root P expected types following boundary (ThreadRunning expected types following env boundary).

Lemma scoped_fold_resume_parent : forall root P expected types following boundary parent rest values active,
  environment_frame_property P -> structured_region_part (resume_region parent) root -> P (resume_environment parent) ->
  scoped_fold_continuation root P expected types following boundary rest -> resume_parent parent rest values=Returned active ->
  scoped_fold_active root P expected types following boundary active.
Proof.
  intros root P expected types following boundary parent rest values active Hstable Hregion Henv Hrest E;unfold resume_parent in E.
  destruct (bind_runtime_values (resume_environment parent) (resume_results parent) values)
    as [local|reason| |reason|reason] eqn:Ebind;cbn [bind_execution] in E;try discriminate.
  inversion E;subst;eapply ScopedFoldRunning;[exact Hregion| |exact Hrest].
  eapply Hstable;[eapply bind_runtime_values_preserves_existing;exact Ebind|exact Henv].
Qed.
Lemma scoped_fold_enter_nested : forall root P expected types following boundary iw parent induction arguments carried body index upper step values rest active,
  environment_frame_property P -> structured_region_part body root -> structured_region_part (resume_region parent) root ->
  P (resume_environment parent) -> scoped_fold_continuation root P expected types following boundary rest ->
  enter_loop iw parent induction arguments carried body index upper step values rest=Returned active ->
  scoped_fold_active root P expected types following boundary active.
Proof.
  intros root P expected types following boundary iw parent induction arguments carried body index upper step values rest active
    Hstable Hbody Hfollowing Henv Hrest E;unfold enter_loop in E.
  destruct (runtime_arguments_check iw carried values);[|discriminate];destruct (index <? upper)%Z.
  - destruct (signed_index_rangeb iw (index+step));[|discriminate].
    destruct (bind_runtime_values (resume_environment parent) (induction::arguments)
      (ScalarBinding (make_bits iw Index index)::values)) as [local|reason| |reason|reason] eqn:Ebind;
      cbn [bind_execution] in E;try discriminate.
    inversion E;subst;eapply ScopedFoldRunning;[exact Hbody| |].
    + eapply Hstable;[eapply bind_runtime_values_preserves_existing;exact Ebind|exact Henv].
    + eapply ScopedFoldLoop;cbn;auto.
  - eapply scoped_fold_resume_parent;eassumption.
Qed.
Lemma scoped_fold_enter_anchor : forall root P expected types following boundary iw parent induction arguments carried index upper step values active,
  environment_frame_property P -> resume_exit parent=expected -> resume_types parent=types -> resume_region parent=following ->
  P (resume_environment parent) -> enter_loop iw parent induction arguments carried root index upper step values boundary=Returned active ->
  scoped_fold_result root P expected types following boundary active.
Proof.
  intros root P expected types following boundary iw parent induction arguments carried index upper step values active
    Hstable Hexit Htypes Hfollowing Henv E;unfold enter_loop in E.
  destruct (runtime_arguments_check iw carried values);[|discriminate];destruct (index <? upper)%Z.
  - destruct (signed_index_rangeb iw (index+step));[|discriminate].
    destruct (bind_runtime_values (resume_environment parent) (induction::arguments)
      (ScalarBinding (make_bits iw Index index)::values)) as [local|reason| |reason|reason] eqn:Ebind;
      cbn [bind_execution] in E;try discriminate.
    inversion E;subst;apply ScopedFoldStillActive;eapply ScopedFoldRunning;[constructor| |].
    + eapply Hstable;[eapply bind_runtime_values_preserves_existing;exact Ebind|exact Henv].
    + eapply ScopedFoldAnchor;cbn;auto.
  - unfold resume_parent in E.
    destruct (bind_runtime_values (resume_environment parent) (resume_results parent) values)
      as [local|reason| |reason|reason] eqn:Ebind;cbn [bind_execution] in E;try discriminate.
    rewrite Hexit,Htypes,Hfollowing in E;inversion E;subst;apply ScopedFoldReturned.
    eapply Hstable;[eapply bind_runtime_values_preserves_existing;exact Ebind|exact Henv].
Qed.
Lemma scoped_fold_resume_continuation : forall root P expected types following boundary iw continuation values active,
  environment_frame_property P -> scoped_fold_continuation root P expected types following boundary continuation ->
  resume_continuation iw continuation values=Returned active -> scoped_fold_result root P expected types following boundary active.
Proof.
  intros root P expected types following boundary iw continuation values active Hstable Hcontinuation E.
  destruct Hcontinuation as [loop Ebody Eexit Etypes Efollowing Henv|parent rest Hfollowing Henv Hrest|
    loop rest Hbody Hfollowing Henv Hrest];cbn [resume_continuation] in E.
  - rewrite Ebody in E;eapply scoped_fold_enter_anchor;eassumption.
  - apply ScopedFoldStillActive;eapply scoped_fold_resume_parent;eassumption.
  - apply ScopedFoldStillActive;eapply scoped_fold_enter_nested with (parent:=loop_parent loop) (body:=loop_region loop);eassumption.
Qed.
Lemma scoped_fold_begin_nested : forall root P expected types following boundary iw parent induction arguments carried body lower upper step values rest active,
  environment_frame_property P -> structured_region_part body root -> structured_region_part (resume_region parent) root ->
  P (resume_environment parent) -> scoped_fold_continuation root P expected types following boundary rest ->
  begin_loop iw parent induction arguments carried body lower upper step values rest=Returned active ->
  scoped_fold_active root P expected types following boundary active.
Proof.
  intros root P expected types following boundary iw parent induction arguments carried body lower upper step values rest active
    Hstable Hbody Hfollowing Henv Hrest E;unfold begin_loop in E.
  destruct (Nat.eqb (length arguments) (length carried) && Nat.eqb (length (resume_results parent)) (length carried));[|discriminate].
  destruct (scalar_arguments_check iw [Index;Index;Index] [lower;upper;step] && runtime_arguments_check iw carried values);[|discriminate].
  destruct lower,upper,step;try discriminate;destruct (0 <? signed_bits iw Index bits1)%Z;[|discriminate].
  eapply scoped_fold_enter_nested with (parent:=parent) (body:=body);eassumption.
Qed.
Lemma scoped_fold_begin_anchor : forall root P expected types following boundary iw parent induction arguments carried lower upper step values active,
  environment_frame_property P -> resume_exit parent=expected -> resume_types parent=types -> resume_region parent=following ->
  P (resume_environment parent) -> begin_loop iw parent induction arguments carried root lower upper step values boundary=Returned active ->
  scoped_fold_result root P expected types following boundary active.
Proof.
  intros root P expected types following boundary iw parent induction arguments carried lower upper step values active
    Hstable Hexit Htypes Hfollowing Henv E;unfold begin_loop in E.
  destruct (Nat.eqb (length arguments) (length carried) && Nat.eqb (length (resume_results parent)) (length carried));[|discriminate].
  destruct (scalar_arguments_check iw [Index;Index;Index] [lower;upper;step] && runtime_arguments_check iw carried values);[|discriminate].
  destruct lower,upper,step;try discriminate;destruct (0 <? signed_bits iw Index bits1)%Z;[|discriminate].
  eapply scoped_fold_enter_anchor;eassumption.
Qed.

Theorem scoped_fold_step_frame : forall root P expected types following boundary iw cfg context control memory active final,
  environment_frame_property P -> check_execution_context iw context=Returned tt ->
  scoped_fold_active root P expected types following boundary control -> step_thread iw cfg context control memory=Returned (active,final) ->
  scoped_fold_result root P expected types following boundary active.
Proof.
  intros root P expected types following boundary iw cfg context control memory active final Hstable Hcontext Hframe E.
  destruct Hframe as [kind carried region env rest Hregion Henv Hrest];destruct region as [exit ids|instruction next].
  - unfold step_thread in E;rewrite Hcontext in E;cbn [bind_execution] in E.
    destruct (exit_eqb exit kind);[|discriminate].
    destruct (lookup_bindings env ids) as [values|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
    destruct (runtime_arguments_check iw carried values);[|discriminate].
    destruct (resume_continuation iw rest values) as [next|reason| |reason|reason] eqn:Eresume;
      cbn [bind_execution] in E;try discriminate;inversion E;subst.
    eapply scoped_fold_resume_continuation;eassumption.
  - pose proof (structured_region_part_next _ _ _ Hregion) as Hnext.
    destruct (primitive_instruction instruction) eqn:Hprimitive.
    + rewrite (step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner Hprimitive Hcontext) in E.
      destruct (eval_instruction_in_context iw cfg context 0 no_nested_runner instruction env memory)
        as [[local state]|reason| |reason|reason] eqn:Einstruction;cbn [bind_execution] in E;try discriminate.
      inversion E;subst;apply ScopedFoldStillActive;eapply ScopedFoldRunning;[exact Hnext| |exact Hrest].
      eapply Hstable;[eapply structured_instruction_preserves_existing;exact Einstruction|exact Henv].
    + destruct instruction as [result operation operands|result view indices|view value indices|
        result view dimension|result source ty|result source offsets sizes steps ty|
        result operation operands|operation operands|condition results branch_types yes no|
        lower upper step induction arguments initial results carried_types body|result operation operands|name];
        cbn [primitive_instruction] in Hprimitive;try discriminate;
        unfold step_thread in E;rewrite Hcontext in E;cbn [bind_execution] in E.
      * destruct (lookup_scalar env condition) as [value|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
        destruct (begin_branch _ _ _ _ _ _ _ _) as [next_control|reason| |reason|reason] eqn:Ebranch;
          cbn [bind_execution] in E;try discriminate;inversion E;subst.
        destruct (structured_region_part_branches _ _ _ _ _ _ _ Hregion) as [Hyes Hno].
        unfold begin_branch in Ebranch;destruct (scalar_arguments_check iw [Integer W1] [value]);[|discriminate].
        destruct value as [ty bits|ty];[|discriminate];destruct (bits=?0)%Z;inversion Ebranch;subst;
          apply ScopedFoldStillActive;eapply ScopedFoldRunning;[exact Hno|exact Henv| |exact Hyes|exact Henv|];
          eapply ScopedFoldBranch;cbn;auto.
      * destruct (lookup_scalar env lower) as [lo|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
        destruct (lookup_scalar env upper) as [hi|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
        destruct (lookup_scalar env step) as [delta|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
        destruct (lookup_bindings env initial) as [values|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
        destruct (begin_loop _ _ _ _ _ _ _ _ _ _ _) as [next_control|reason| |reason|reason] eqn:Eloop;
          cbn [bind_execution] in E;try discriminate;inversion E;subst;apply ScopedFoldStillActive.
        eapply scoped_fold_begin_nested with (parent:={|resume_exit:=kind;resume_types:=carried;
          resume_results:=results;resume_region:=next;resume_environment:=env|});
          [exact Hstable| |exact Hnext|exact Henv|exact Hrest|exact Eloop].
        eapply structured_region_part_loop;exact Hregion.
Qed.

Theorem scoped_readonly_fold_access : forall root P expected types following boundary iw cfg context control memory event,
  readonly_regionb root=true -> scoped_fold_active root P expected types following boundary control ->
  thread_access iw cfg context control memory=Returned (Some event) -> event_mode event=ReadAccess.
Proof.
  intros root P expected types following boundary iw cfg context control memory event Hread Hframe E.
  destruct Hframe as [kind carried region env rest Hregion Henv Hrest].
  eapply readonly_control_access_mode with (root:=root)
    (control:=ThreadRunning kind carried region env FinishThread);[exact Hread| |exact E].
  split;[exact Hregion|];split;exact I.
Qed.
