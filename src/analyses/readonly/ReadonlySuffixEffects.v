(** * Per-step readonly effects before a distinguished suffix boundary. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep AccessEvents Trace.
From Kcert.Analyses Require Import readonly.ReadonlyRegion admission.OwnedBlockLocalAdmission.
Import ListNotations.
Open Scope Z_scope.
Inductive readonly_suffix_continuation ids following rootenv : thread_continuation->Prop :=
| ReadonlySuffixTerminal : readonly_suffix_continuation ids following rootenv
    (ResumeBranch(phase_local_parent ids following rootenv)FinishThread)
| ReadonlySuffixTerminalLoop : forall frame,
    loop_parent frame=phase_local_parent ids following rootenv ->readonly_regionb(loop_region frame)=true ->
    readonly_suffix_continuation ids following rootenv(ResumeLoop frame FinishThread)
| ReadonlySuffixBranch : forall parent rest,readonly_regionb(resume_region parent)=true ->
    readonly_suffix_continuation ids following rootenv rest ->
    readonly_suffix_continuation ids following rootenv(ResumeBranch parent rest)
| ReadonlySuffixLoop : forall frame rest,readonly_regionb(loop_region frame)=true ->
    readonly_regionb(resume_region(loop_parent frame))=true ->readonly_suffix_continuation ids following rootenv rest ->
    readonly_suffix_continuation ids following rootenv(ResumeLoop frame rest).
Inductive readonly_suffix_control ids following rootenv : thread_control->Prop :=
| ReadonlySuffixReady : forall local,readonly_suffix_control ids following rootenv
    (ThreadRunning ReturnExit [] following local FinishThread)
| ReadonlySuffixRunning : forall expected types region env rest,readonly_regionb region=true ->
    readonly_suffix_continuation ids following rootenv rest ->
    readonly_suffix_control ids following rootenv(ThreadRunning expected types region env rest).
Lemma readonly_suffix_resume_parent : forall ids following rootenv parent rest values active,
  readonly_regionb(resume_region parent)=true ->readonly_suffix_continuation ids following rootenv rest ->
  resume_parent parent rest values=Returned active ->readonly_suffix_control ids following rootenv active.
Proof.
  intros ids following rootenv parent rest values active Read Rest E;unfold resume_parent in E.
  destruct(bind_runtime_values(resume_environment parent)(resume_results parent)values)as [local|r| |r|r];
    cbn [bind_execution]in E;try discriminate;inversion E;subst;constructor;assumption.
Qed.
Lemma readonly_suffix_enter_loop : forall ids following rootenv iw parent induction arguments types body iv upper stride
    rest values active,
  readonly_regionb body=true ->readonly_regionb(resume_region parent)=true ->
  readonly_suffix_continuation ids following rootenv rest ->
  enter_loop iw parent induction arguments types body iv upper stride values rest=Returned active ->
  readonly_suffix_control ids following rootenv active.
Proof.
  intros ids following rootenv iw parent induction arguments types body iv upper stride rest values active Body Read Rest E.
  unfold enter_loop in E;destruct(runtime_arguments_check iw types values);[|discriminate];destruct(iv<?upper).
  - destruct(signed_index_rangeb iw(iv+stride));[|discriminate].
    destruct(bind_runtime_values(resume_environment parent)(induction::arguments)
      (ScalarBinding(make_bits iw Index iv)::values))as [local|r| |r|r];cbn [bind_execution]in E;try discriminate.
    inversion E;subst;constructor;[exact Body|constructor;cbn;assumption].
  - eapply readonly_suffix_resume_parent;eassumption.
Qed.
Lemma readonly_suffix_enter_terminal_loop : forall ids following rootenv iw induction arguments types body iv upper stride values active,
  readonly_regionb body=true ->
  enter_loop iw(phase_local_parent ids following rootenv)induction arguments types body iv upper stride values FinishThread=Returned active ->
  readonly_suffix_control ids following rootenv active.
Proof.
  intros ids following rootenv iw induction arguments types body iv upper stride values active Body E.
  unfold enter_loop in E;destruct(runtime_arguments_check iw types values);[|discriminate];destruct(iv<?upper).
  - destruct(signed_index_rangeb iw(iv+stride));[|discriminate].
    destruct(bind_runtime_values rootenv(induction::arguments)(ScalarBinding(make_bits iw Index iv)::values))
      as [local|r| |r|r]eqn:Bindings.
    all:cbn [phase_local_parent resume_environment]in E;rewrite Bindings in E;cbn [bind_execution]in E;try discriminate.
    inversion E;subst;apply ReadonlySuffixRunning;[exact Body|].
    apply ReadonlySuffixTerminalLoop;[reflexivity|exact Body].
  - unfold resume_parent in E;cbn [phase_local_parent resume_environment resume_results]in E.
    destruct(bind_runtime_values rootenv ids values)as [local|r| |r|r];cbn [bind_execution]in E;try discriminate.
    inversion E;subst;apply ReadonlySuffixReady.
Qed.
Lemma readonly_suffix_resume_continuation : forall ids following rootenv iw rest values active,
  readonly_suffix_continuation ids following rootenv rest ->resume_continuation iw rest values=Returned active ->
  readonly_suffix_control ids following rootenv active.
Proof.
  intros ids following rootenv iw rest values active Rest E;destruct Rest as [|frame Parent Body|parent rest Read Rest|frame rest Body Read Rest].
  - cbn [resume_continuation]in E;unfold resume_parent in E;cbn [phase_local_parent resume_environment resume_results]in E.
    destruct(bind_runtime_values rootenv ids values)as [local|r| |r|r];cbn [bind_execution]in E;try discriminate.
    inversion E;subst;apply ReadonlySuffixReady.
  - cbn [resume_continuation]in E;rewrite Parent in E;eapply readonly_suffix_enter_terminal_loop;[exact Body|exact E].
  - cbn [resume_continuation]in E;eapply readonly_suffix_resume_parent;eassumption.
  - cbn [resume_continuation]in E;eapply readonly_suffix_enter_loop with(parent:=loop_parent frame)(body:=loop_region frame);eassumption.
Qed.
Lemma readonly_suffix_begin_loop : forall ids following rootenv iw parent induction arguments types body lower upper stride
    rest values active,
  readonly_regionb body=true ->readonly_regionb(resume_region parent)=true ->
  readonly_suffix_continuation ids following rootenv rest ->
  begin_loop iw parent induction arguments types body lower upper stride values rest=Returned active ->
  readonly_suffix_control ids following rootenv active.
Proof.
  intros ids following rootenv iw parent induction arguments types body lower upper stride rest values active Body Read Rest E.
  unfold begin_loop in E.
  destruct(Nat.eqb(length arguments)(length types)&&Nat.eqb(length(resume_results parent))(length types));[|discriminate].
  destruct(scalar_arguments_check iw [Index;Index;Index][lower;upper;stride]&&runtime_arguments_check iw types values);[|discriminate].
  destruct lower,upper,stride;try discriminate;destruct(0<?signed_bits iw Index bits1);[|discriminate].
  eapply readonly_suffix_enter_loop with(parent:=parent)(body:=body);eassumption.
Qed.
Lemma readonly_suffix_begin_branch : forall ids following rootenv iw parent types yes no condition env rest active,
  readonly_regionb yes=true ->readonly_regionb no=true ->readonly_regionb(resume_region parent)=true ->
  readonly_suffix_continuation ids following rootenv rest ->
  begin_branch iw parent types yes no condition env rest=Returned active ->readonly_suffix_control ids following rootenv active.
Proof.
  intros ids following rootenv iw parent types yes no condition env rest active Yes No Read Rest E;unfold begin_branch in E.
  destruct(scalar_arguments_check iw [Integer W1][condition]);[|discriminate].
  destruct condition;[|discriminate];inversion E;subst;constructor;[destruct(bits=?0);assumption|constructor;assumption].
Qed.
Theorem readonly_suffix_step_effects : forall ids following rootenv iw cfg context control memory active final,
  readonly_suffix_control ids following rootenv control ->
  (forall local,control<>ThreadRunning ReturnExit [] following local FinishThread) ->
  step_thread iw cfg context control memory=Returned(active,final) ->
  readonly_suffix_control ids following rootenv active /\final=memory.
Proof.
  intros ids following rootenv iw cfg context control memory active final Shape NotReady E.
  destruct Shape as [local|expected types region env rest Read Rest].
  { exfalso;apply(NotReady local);reflexivity. }
  destruct(check_execution_context iw context)as [[]|r| |r|r]eqn:Ec.
  2-5:unfold step_thread in E;rewrite Ec in E;discriminate.
  destruct region as [kind operands|instruction next].
  - pose proof(step_thread_control_keeps_memory iw cfg context expected types (RegionEnd kind operands)env rest memory active final I E)as Memory.
    unfold step_thread in E;rewrite Ec in E;cbn [bind_execution]in E.
    destruct(exit_eqb kind expected);[|discriminate].
    destruct(lookup_bindings env operands)as [values|r| |r|r];cbn [bind_execution]in E;try discriminate.
    destruct(runtime_arguments_check iw types values);[|discriminate].
    destruct(resume_continuation iw rest values)as [resumed|r| |r|r]eqn:Er;cbn [bind_execution]in E;try discriminate.
    inversion E;subst;split;[eapply readonly_suffix_resume_continuation;eassumption|reflexivity].
  - destruct(readonly_region_head _ _ Read)as [Head Next].
    destruct(primitive_instruction instruction)eqn:Primitive.
    + rewrite(step_thread_primitive_correspondence iw cfg context expected types instruction next env rest memory 0 no_nested_runner Primitive Ec)in E.
      destruct(eval_instruction_in_context _ _ _ _ _ _ _ _)as [[local after]|r| |r|r]eqn:Ei;
        cbn [bind_execution]in E;try discriminate;inversion E;subst;split.
      * constructor;assumption.
      * eapply readonly_primitive_memory;[|exact Ei].
        destruct instruction;cbn [primitive_instruction]in Primitive;try discriminate;exact Head.
    + pose proof(step_thread_control_keeps_memory iw cfg context expected types (RegionDo instruction next)env rest memory active final Primitive E)as Memory.
      split;[|exact Memory].
      unfold step_thread in E;rewrite Ec in E;cbn [bind_execution]in E.
      destruct instruction;cbn [primitive_instruction]in Primitive;try discriminate.
      * cbn [readonly_instructionb]in Head;apply Bool.andb_true_iff in Head as [Yes No].
        destruct(lookup_scalar env condition)as [value|r| |r|r];cbn [bind_execution]in E;try discriminate.
        destruct(begin_branch _ _ _ _ _ _ _ _)as [resumed|r| |r|r]eqn:Eb;cbn [bind_execution]in E;try discriminate.
        inversion E;subst;eapply readonly_suffix_begin_branch with(parent:={|resume_exit:=expected;resume_types:=types;resume_results:=results;resume_region:=next;resume_environment:=env|});[exact Yes|exact No|exact Next|exact Rest|exact Eb].
      * destruct(lookup_scalar env lower)as [lo|r| |r|r];cbn [bind_execution]in E;try discriminate.
        destruct(lookup_scalar env upper)as [hi|r| |r|r];cbn [bind_execution]in E;try discriminate.
        destruct(lookup_scalar env step)as [delta|r| |r|r];cbn [bind_execution]in E;try discriminate.
        destruct(lookup_bindings env initial)as [values|r| |r|r];cbn [bind_execution]in E;try discriminate.
        destruct(begin_loop _ _ _ _ _ _ _ _ _ _ _)as [resumed|r| |r|r]eqn:Eb;cbn [bind_execution]in E;try discriminate.
        inversion E;subst;eapply readonly_suffix_begin_loop with(parent:={|resume_exit:=expected;resume_types:=types;resume_results:=results;resume_region:=next;resume_environment:=env|});[exact Head|exact Next|exact Rest|exact Eb].
Qed.
Lemma readonly_suffix_initial : forall ids following env types region,
  readonly_regionb region=true ->readonly_suffix_control ids following env
    (ThreadRunning YieldExit types region env(ResumeBranch(phase_local_parent ids following env)FinishThread)).
Proof. intros;constructor;[assumption|constructor]. Qed.
