(** * Residual control for one unconditional top-level collective barrier.
    Local branches and loops have no barriers. Their saved parents retain the
    unique remaining barrier. This structural invariant applies to every
    successful small step and requires no completed execution witness. *)
From Stdlib Require Import Lists.List Bool.Bool NArith.NArith ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeStructured StructuredIR RuntimeBinding.
From Kcert.Spec.target Require Import Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence FixedViews.
Import ListNotations.
Inductive single_barrier_prefix operation following:structured_region->Prop :=
  | SingleBarrierHere:single_barrier_prefix operation following(RegionDo(BarrierInstruction operation[])following)
  | SingleBarrierBefore:forall instruction region,
      fixed_views_instruction instruction=true ->single_barrier_prefix operation following region ->
      single_barrier_prefix operation following(RegionDo instruction region).
Inductive single_barrier_before operation following:thread_control->Prop :=
  | SingleBarrierTop:forall region env,
      single_barrier_prefix operation following region ->
      single_barrier_before operation following(ThreadRunning ReturnExit[]region env FinishThread)
  | SingleBarrierLocal:forall expected types region env continuation,
      fixed_views_region region=true ->single_barrier_continuation operation following continuation ->
      single_barrier_before operation following(ThreadRunning expected types region env continuation)
with single_barrier_continuation operation following:thread_continuation->Prop :=
  | SingleBarrierBranch:forall parent rest,
      single_barrier_before operation following(ThreadRunning(resume_exit parent)(resume_types parent)
        (resume_region parent)(resume_environment parent)rest) ->
      single_barrier_continuation operation following(ResumeBranch parent rest)
  | SingleBarrierLoop:forall loop rest,
      fixed_views_region(loop_region loop)=true ->
      single_barrier_before operation following(ThreadRunning(resume_exit(loop_parent loop))(resume_types(loop_parent loop))
        (resume_region(loop_parent loop))(resume_environment(loop_parent loop))rest) ->
      single_barrier_continuation operation following(ResumeLoop loop rest).
Lemma single_barrier_before_unfinished : forall operation following control,
  single_barrier_before operation following control ->control<>ThreadFinished.
Proof. intros operation following control Before;inversion Before;discriminate. Qed.
Lemma single_barrier_before_environment : forall operation following expected types region env rest local,
  single_barrier_before operation following(ThreadRunning expected types region env rest) ->
  single_barrier_before operation following(ThreadRunning expected types region local rest).
Proof. intros;inversion H;subst;[apply SingleBarrierTop|apply SingleBarrierLocal];assumption. Qed.
Lemma single_barrier_resume_parent : forall operation following parent rest values active,
  single_barrier_before operation following(ThreadRunning(resume_exit parent)(resume_types parent)
    (resume_region parent)(resume_environment parent)rest) ->
  resume_parent parent rest values=Returned active ->single_barrier_before operation following active.
Proof.
  intros operation following parent rest values active Before Resume;unfold resume_parent in Resume.
  destruct(bind_runtime_values _ _ _)as [local|reason| |reason|reason];cbn [bind_execution]in Resume;try discriminate.
  inversion Resume;subst;eapply single_barrier_before_environment;exact Before.
Qed.
Lemma single_barrier_enter_loop : forall operation following iw parent induction arguments types body index upper stride values rest active,
  fixed_views_region body=true ->single_barrier_before operation following(ThreadRunning(resume_exit parent)(resume_types parent)
    (resume_region parent)(resume_environment parent)rest) ->
  enter_loop iw parent induction arguments types body index upper stride values rest=Returned active ->
  single_barrier_before operation following active.
Proof.
  intros operation following iw parent induction arguments types body index upper stride values rest active Body Before Enter.
  unfold enter_loop in Enter;destruct(runtime_arguments_check _ _ _);[|discriminate].
  destruct(index<?upper)%Z.
  - destruct(signed_index_rangeb _ _);[|discriminate].
    destruct(bind_runtime_values _ _ _)as [local|reason| |reason|reason];cbn [bind_execution]in Enter;try discriminate.
    inversion Enter;subst;apply SingleBarrierLocal;[exact Body|].
    apply SingleBarrierLoop;[exact Body|exact Before].
  - eapply single_barrier_resume_parent;eassumption.
Qed.
Lemma single_barrier_resume_continuation : forall operation following iw continuation values active,
  single_barrier_continuation operation following continuation ->resume_continuation iw continuation values=Returned active ->
  single_barrier_before operation following active.
Proof.
  intros operation following iw continuation values active Before Resume;destruct Before.
  - eapply single_barrier_resume_parent;eassumption.
  - eapply single_barrier_enter_loop;eassumption.
Qed.
Lemma single_barrier_begin_loop : forall operation following iw parent induction arguments types body lower upper stride values rest active,
  fixed_views_region body=true ->single_barrier_before operation following(ThreadRunning(resume_exit parent)(resume_types parent)
    (resume_region parent)(resume_environment parent)rest) ->
  begin_loop iw parent induction arguments types body lower upper stride values rest=Returned active ->
  single_barrier_before operation following active.
Proof.
  intros operation following iw parent induction arguments types body lower upper stride values rest active Body Before Begin.
  unfold begin_loop in Begin;destruct(_&&_);[|discriminate];destruct(_&&_);[|discriminate].
  destruct lower,upper,stride;try discriminate;destruct(0<?signed_bits iw Index bits1)%Z;[|discriminate].
  eapply single_barrier_enter_loop;eassumption.
Qed.
Lemma single_barrier_begin_branch : forall operation following iw parent types yes no condition env rest active,
  fixed_views_region yes=true ->fixed_views_region no=true ->
  single_barrier_before operation following(ThreadRunning(resume_exit parent)(resume_types parent)
    (resume_region parent)(resume_environment parent)rest) ->
  begin_branch iw parent types yes no condition env rest=Returned active ->single_barrier_before operation following active.
Proof.
  intros operation following iw parent types yes no condition env rest active Yes No Before Begin.
  unfold begin_branch in Begin;destruct(scalar_arguments_check _ _ _);[|discriminate].
  destruct condition;[|discriminate];inversion Begin;subst;apply SingleBarrierLocal.
  - destruct(bits=?0)%Z;assumption.
  - apply SingleBarrierBranch;exact Before.
Qed.
Theorem single_barrier_before_step : forall operation following iw cfg context control memory active final,
  single_barrier_before operation following control ->step_thread iw cfg context control memory=Returned(active,final) ->
  single_barrier_before operation following active.
Proof.
  intros operation following iw cfg context control memory active final Before Step.
  destruct(check_execution_context iw context)as [[]|reason| |reason|reason]eqn:Context.
  2-5:unfold step_thread in Step;rewrite Context in Step;discriminate.
  destruct Before as [region env Prefix|expected types region env rest Fixed Continuation].
  - destruct Prefix as [|instruction region Fixed Prefix].
    + unfold step_thread,eval_instruction_in_context in Step;rewrite Context in Step;discriminate.
    + destruct(primitive_instruction instruction)eqn:Primitive.
      * rewrite(step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner Primitive Context)in Step.
        destruct(eval_instruction_in_context _ _ _ _ _ _ _ _)as [[local written]|reason| |reason|reason];cbn [bind_execution]in Step;try discriminate.
        inversion Step;subst;apply SingleBarrierTop;exact Prefix.
      * destruct instruction;cbn [primitive_instruction]in Primitive;try discriminate;unfold step_thread in Step;rewrite Context in Step;cbn [bind_execution]in Step.
        -- apply Bool.andb_true_iff in Fixed as [Yes No].
           destruct(lookup_scalar _ _)as [condition_value|reason| |reason|reason];cbn [bind_execution]in Step;try discriminate.
           destruct(begin_branch _ _ _ _ _ _ _ _)as [next|reason| |reason|reason]eqn:Branch;cbn [bind_execution]in Step;try discriminate.
           inversion Step;subst;eapply single_barrier_begin_branch;[exact Yes|exact No| |exact Branch].
           apply SingleBarrierTop;exact Prefix.
        -- destruct(lookup_scalar _ _)as [lo|reason| |reason|reason];cbn [bind_execution]in Step;try discriminate.
           destruct(lookup_scalar _ _)as [hi|reason| |reason|reason];cbn [bind_execution]in Step;try discriminate.
           destruct(lookup_scalar _ _)as [stride|reason| |reason|reason];cbn [bind_execution]in Step;try discriminate.
           destruct(lookup_bindings _ _)as [values|reason| |reason|reason];cbn [bind_execution]in Step;try discriminate.
           destruct(begin_loop _ _ _ _ _ _ _ _ _ _ _)as [next|reason| |reason|reason]eqn:Loop;cbn [bind_execution]in Step;try discriminate.
           inversion Step;subst;eapply single_barrier_begin_loop;[exact Fixed| |exact Loop].
           apply SingleBarrierTop;exact Prefix.
  - destruct region as [kind ids|instruction region].
    + unfold step_thread in Step;rewrite Context in Step;cbn [bind_execution]in Step.
      destruct(exit_eqb _ _);[|discriminate].
      destruct(lookup_bindings _ _)as [values|reason| |reason|reason];cbn [bind_execution]in Step;try discriminate.
      destruct(runtime_arguments_check _ _ _);[|discriminate].
      destruct(resume_continuation _ _ _)as [next|reason| |reason|reason]eqn:Resume;cbn [bind_execution]in Step;try discriminate.
      inversion Step;subst;eapply single_barrier_resume_continuation;eassumption.
    + cbn [fixed_views_region]in Fixed;apply Bool.andb_true_iff in Fixed as [Instruction Region].
      destruct(primitive_instruction instruction)eqn:Primitive.
      * rewrite(step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner Primitive Context)in Step.
        destruct(eval_instruction_in_context _ _ _ _ _ _ _ _)as [[local written]|reason| |reason|reason];cbn [bind_execution]in Step;try discriminate.
        inversion Step;subst;apply SingleBarrierLocal;assumption.
      * destruct instruction;cbn [primitive_instruction]in Primitive;try discriminate;unfold step_thread in Step;rewrite Context in Step;cbn [bind_execution]in Step.
        -- apply Bool.andb_true_iff in Instruction as [Yes No].
           destruct(lookup_scalar _ _)as [condition_value|reason| |reason|reason];cbn [bind_execution]in Step;try discriminate.
           destruct(begin_branch _ _ _ _ _ _ _ _)as [next|reason| |reason|reason]eqn:Branch;cbn [bind_execution]in Step;try discriminate.
           inversion Step;subst;eapply single_barrier_begin_branch;[exact Yes|exact No| |exact Branch].
           apply SingleBarrierLocal;assumption.
        -- destruct(lookup_scalar _ _)as [lo|reason| |reason|reason];cbn [bind_execution]in Step;try discriminate.
           destruct(lookup_scalar _ _)as [hi|reason| |reason|reason];cbn [bind_execution]in Step;try discriminate.
           destruct(lookup_scalar _ _)as [stride|reason| |reason|reason];cbn [bind_execution]in Step;try discriminate.
           destruct(lookup_bindings _ _)as [values|reason| |reason|reason];cbn [bind_execution]in Step;try discriminate.
           destruct(begin_loop _ _ _ _ _ _ _ _ _ _ _)as [next|reason| |reason|reason]eqn:Loop;cbn [bind_execution]in Step;try discriminate.
           inversion Step;subst;eapply single_barrier_begin_loop;[exact Instruction| |exact Loop].
           apply SingleBarrierLocal;assumption.
Qed.
Lemma single_barrier_before_arrival : forall operation following expected types actual operands region env rest,
  single_barrier_before operation following(ThreadRunning expected types(RegionDo(BarrierInstruction actual operands)region)env rest) ->
  actual=operation /\operands=[] /\region=following /\expected=ReturnExit /\types=[] /\rest=FinishThread.
Proof.
  intros operation following expected types actual operands region env rest Before;inversion Before;subst.
  - match goal with Prefix:single_barrier_prefix _ _ _ |- _=>inversion Prefix;subst;[repeat split;reflexivity|discriminate] end.
  - match goal with Fixed:fixed_views_region _=true |- _=>cbn [fixed_views_region fixed_views_instruction]in Fixed;discriminate end.
Qed.
