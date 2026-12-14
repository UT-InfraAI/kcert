(** * Typed readonly control with an executable terminal suffix.
    The auxiliary control closes a readonly region with an empty return.  The
    actual control instead binds its typed results and reaches an arbitrary
    publishing suffix.  Only the continuation is changed; every readonly
    instruction and saved loop frame is retained. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeStructured StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext ThreadStep.
From Kcert.Analyses Require Import contextual.ContextualValueControlAdmission admission.OwnedBlockLocalAdmission.
Import ListNotations.
Open Scope Z_scope.
Definition cut_empty_region:=RegionEnd ReturnExit [].
Inductive readonly_continuation_cut ids following rootenv : thread_continuation->thread_continuation->Prop :=
| ReadonlyCutTerminal : readonly_continuation_cut ids following rootenv
    (ResumeBranch(phase_local_parent ids following rootenv)FinishThread)
    (ResumeBranch(phase_local_parent ids cut_empty_region rootenv)FinishThread)
| ReadonlyCutBranch : forall parent actual erased,
    readonly_continuation_cut ids following rootenv actual erased ->
    readonly_continuation_cut ids following rootenv (ResumeBranch parent actual)(ResumeBranch parent erased)
| ReadonlyCutLoop : forall frame actual erased,
    readonly_continuation_cut ids following rootenv actual erased ->
    readonly_continuation_cut ids following rootenv (ResumeLoop frame actual)(ResumeLoop frame erased).
Inductive readonly_control_cut ids following rootenv : thread_control->thread_control->Prop :=
| ReadonlyCutReady : forall local,readonly_control_cut ids following rootenv
    (ThreadRunning ReturnExit [] following local FinishThread)
    (ThreadRunning ReturnExit [] cut_empty_region local FinishThread)
| ReadonlyCutRunning : forall expected types region env actual erased,
    readonly_continuation_cut ids following rootenv actual erased ->
    readonly_control_cut ids following rootenv
      (ThreadRunning expected types region env actual)(ThreadRunning expected types region env erased).
Lemma readonly_cut_resume_parent : forall ids following rootenv parent actual erased values next,
  readonly_continuation_cut ids following rootenv actual erased ->
  resume_parent parent erased values=Returned next ->exists active,
    resume_parent parent actual values=Returned active /\ readonly_control_cut ids following rootenv active next.
Proof.
  intros ids following rootenv parent actual erased values next Cut E;unfold resume_parent in E|-*.
  destruct(bind_runtime_values(resume_environment parent)(resume_results parent)values)as [local|r| |r|r];
    cbn [bind_execution]in E|-*;try discriminate.
  inversion E;subst; eexists;split;[reflexivity|constructor;exact Cut].
Qed.
Lemma readonly_cut_enter_loop : forall ids following rootenv iw parent induction arguments types body iv upper stride
    actual erased values next,
  readonly_continuation_cut ids following rootenv actual erased ->
  enter_loop iw parent induction arguments types body iv upper stride values erased=Returned next ->exists active,
    enter_loop iw parent induction arguments types body iv upper stride values actual=Returned active /\
    readonly_control_cut ids following rootenv active next.
Proof.
  intros ids following rootenv iw parent induction arguments types body iv upper stride actual erased values next Cut E.
  unfold enter_loop in E|-*;destruct(runtime_arguments_check iw types values);[|discriminate].
  destruct(iv<?upper);[|eapply readonly_cut_resume_parent;eassumption].
  destruct(signed_index_rangeb iw(iv+stride));[|discriminate].
  destruct(bind_runtime_values(resume_environment parent)(induction::arguments)
    (ScalarBinding(make_bits iw Index iv)::values))as [local|r| |r|r];cbn [bind_execution]in E|-*;try discriminate.
  inversion E;subst;eexists;split;[reflexivity|constructor;constructor;exact Cut].
Qed.
Lemma readonly_cut_resume_continuation : forall ids following rootenv iw actual erased values next,
  readonly_continuation_cut ids following rootenv actual erased ->
  resume_continuation iw erased values=Returned next ->exists active,
    resume_continuation iw actual values=Returned active /\ readonly_control_cut ids following rootenv active next.
Proof.
  intros ids following rootenv iw actual erased values next Cut E;destruct Cut.
  - cbn [resume_continuation]in E|-*;unfold resume_parent in E|-*.
    cbn [phase_local_parent resume_environment resume_results]in E|-*.
    destruct(bind_runtime_values rootenv ids values)as [local|r| |r|r];cbn [bind_execution]in E|-*;try discriminate.
    inversion E;subst;eexists;split;[reflexivity|constructor].
  - cbn [resume_continuation]in E|-*;eapply readonly_cut_resume_parent;eassumption.
  - cbn [resume_continuation]in E|-*;eapply readonly_cut_enter_loop;eassumption.
Qed.
Lemma readonly_cut_begin_loop : forall ids following rootenv iw parent induction arguments types body lower upper stride
    actual erased values next,
  readonly_continuation_cut ids following rootenv actual erased ->
  begin_loop iw parent induction arguments types body lower upper stride values erased=Returned next ->exists active,
    begin_loop iw parent induction arguments types body lower upper stride values actual=Returned active /\
    readonly_control_cut ids following rootenv active next.
Proof.
  intros ids following rootenv iw parent induction arguments types body lower upper stride actual erased values next Cut E.
  unfold begin_loop in E|-*.
  destruct(Nat.eqb(length arguments)(length types)&&Nat.eqb(length(resume_results parent))(length types));[|discriminate].
  destruct(scalar_arguments_check iw [Index;Index;Index][lower;upper;stride]&&runtime_arguments_check iw types values);[|discriminate].
  destruct lower,upper,stride;try discriminate;destruct(0<?signed_bits iw Index bits1);[|discriminate].
  eapply readonly_cut_enter_loop;eassumption.
Qed.
Lemma readonly_cut_begin_branch : forall ids following rootenv iw parent types yes no condition env actual erased next,
  readonly_continuation_cut ids following rootenv actual erased ->
  begin_branch iw parent types yes no condition env erased=Returned next ->exists active,
    begin_branch iw parent types yes no condition env actual=Returned active /\
    readonly_control_cut ids following rootenv active next.
Proof.
  intros ids following rootenv iw parent types yes no condition env actual erased next Cut E;unfold begin_branch in E|-*.
  destruct(scalar_arguments_check iw [Integer W1][condition]);[|discriminate].
  destruct condition;[|discriminate];inversion E;subst;eexists;split;[reflexivity|constructor;constructor;exact Cut].
Qed.
Theorem readonly_cut_step_transport : forall ids following rootenv iw cfg context expected types region env actual erased
    memory next final,
  readonly_continuation_cut ids following rootenv actual erased ->
  step_thread iw cfg context(ThreadRunning expected types region env erased)memory=Returned(next,final) ->exists active,
    step_thread iw cfg context(ThreadRunning expected types region env actual)memory=Returned(active,final) /\
    readonly_control_cut ids following rootenv active next.
Proof.
  intros ids following rootenv iw cfg context expected types region env actual erased memory next final Cut E.
  destruct(check_execution_context iw context)as [[]|r| |r|r]eqn:Ec.
  2-5:unfold step_thread in E;rewrite Ec in E;discriminate.
  destruct region as [kind operands|instruction rest].
  - unfold step_thread in E|-*;rewrite Ec in E|-*;cbn [bind_execution]in E|-*.
    destruct(exit_eqb kind expected);[|discriminate].
    destruct(lookup_bindings env operands)as [values|r| |r|r];cbn [bind_execution]in E|-*;try discriminate.
    destruct(runtime_arguments_check iw types values);[|discriminate].
    destruct(resume_continuation iw erased values)as [resumed|r| |r|r]eqn:Er;cbn [bind_execution]in E;try discriminate.
    inversion E;subst.
    destruct(readonly_cut_resume_continuation _ _ _ _ _ _ _ _ Cut Er)as [active[Ea Related]].
    exists active;rewrite Ea;cbn [bind_execution];auto.
  - destruct(primitive_instruction instruction)eqn:Ep.
    + rewrite(step_thread_primitive_correspondence iw cfg context expected types instruction rest env erased memory 0 no_nested_runner Ep Ec)in E.
      rewrite(step_thread_primitive_correspondence iw cfg context expected types instruction rest env actual memory 0 no_nested_runner Ep Ec).
      destruct(eval_instruction_in_context _ _ _ _ _ _ _ _)as [[local after]|r| |r|r]eqn:Ei;
        cbn [bind_execution]in E|-*;try discriminate.
      inversion E;subst;eexists;split;[reflexivity|constructor;exact Cut].
    + unfold step_thread in E|-*;rewrite Ec in E|-*;cbn [bind_execution]in E|-*.
      destruct instruction;cbn [primitive_instruction]in Ep;try discriminate.
      * destruct(lookup_scalar env condition)as [value|r| |r|r];cbn [bind_execution]in E|-*;try discriminate.
        destruct(begin_branch _ _ _ _ _ _ _ erased)as [resumed|r| |r|r]eqn:Eb;cbn [bind_execution]in E;try discriminate.
        inversion E;subst.
        destruct(readonly_cut_begin_branch _ _ _ _ _ _ _ _ _ _ _ _ _ Cut Eb)as [active[Ea Related]].
        exists active;rewrite Ea;cbn [bind_execution];auto.
      * destruct(lookup_scalar env lower)as [lo|r| |r|r];cbn [bind_execution]in E|-*;try discriminate.
        destruct(lookup_scalar env upper)as [hi|r| |r|r];cbn [bind_execution]in E|-*;try discriminate.
        destruct(lookup_scalar env step)as [delta|r| |r|r];cbn [bind_execution]in E|-*;try discriminate.
        destruct(lookup_bindings env initial)as [values|r| |r|r];cbn [bind_execution]in E|-*;try discriminate.
        destruct(begin_loop _ _ _ _ _ _ _ _ _ _ erased)as [resumed|r| |r|r]eqn:Eb;cbn [bind_execution]in E;try discriminate.
        inversion E;subst.
        destruct(readonly_cut_begin_loop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Cut Eb)as [active[Ea Related]].
        exists active;rewrite Ea;cbn [bind_execution];auto.
Qed.
