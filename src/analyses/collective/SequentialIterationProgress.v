(** * Internal body facts survive actual consecutive-loop execution.
    The pass proves initialization and primitive-step preservation once.
    Saved parent controls and active indices use existing loop semantics. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Trace.
From Kcert.Analyses Require Import memory.RankOneAccess execution.IterationFootprints prefix.PurePrefix execution.IterationControl correspondence.SerialIterationContinuation execution.SequentialIterationControl.
Import ListNotations.
Open Scope Z_scope.

Definition sequential_body_predicate := sequential_iteration_loop -> Z -> structured_region -> runtime_environment -> Prop.

Definition sequential_progress_initializes iw context prefix initial loops stride (P:sequential_body_predicate) :=
  forall done loop remaining parent round local,
    loops=done++loop::remaining -> eval_pure_prefix iw context prefix initial=Returned parent ->
    0<=round -> sequential_loop_start loop+round*stride<sequential_loop_limit loop ->
    bind_fresh parent (sequential_loop_induction loop)
      (ScalarBinding (Bits Index (sequential_loop_start loop+round*stride)))=Returned local ->
    P loop (sequential_loop_start loop+round*stride) (sequential_loop_body loop) local.

Definition sequential_progress_preserved iw cfg context loops (P:sequential_body_predicate) :=
  forall loop index instruction following env memory after final,
    In loop loops -> iteration_instruction_in instruction (sequential_loop_body loop) ->
    P loop index (RegionDo instruction following) env ->
    eval_instruction_in_context iw cfg context 0 no_nested_runner instruction env memory=Returned (after,final) ->
    P loop index following after.

Inductive sequential_iteration_progress iw context prefix initial loops stride (P:sequential_body_predicate) : thread_control->Prop :=
  | SequentialProgressPrefix : forall done remaining env,
      prefix=done++remaining -> eval_pure_prefix iw context done initial=Returned env ->
      sequential_iteration_progress iw context prefix initial loops stride P
        (ThreadRunning ReturnExit [] (sequential_prefix_region remaining loops) env FinishThread)
  | SequentialProgressBoundary : forall done remaining parent,
      loops=done++remaining -> eval_pure_prefix iw context prefix initial=Returned parent ->
      sequential_iteration_progress iw context prefix initial loops stride P
        (ThreadRunning ReturnExit [] (sequential_loop_region remaining) parent FinishThread)
  | SequentialProgressBody : forall done loop remaining parent suffix local round,
      loops=done++loop::remaining -> eval_pure_prefix iw context prefix initial=Returned parent ->
      0<=round -> sequential_loop_start loop+round*stride<sequential_loop_limit loop ->
      iteration_suffix suffix (sequential_loop_body loop) ->
      P loop (sequential_loop_start loop+round*stride) suffix local ->
      sequential_iteration_progress iw context prefix initial loops stride P
        (ThreadRunning YieldExit [] suffix local
          (ResumeLoop (iteration_resume_continuation parent (sequential_loop_region remaining)
            (sequential_loop_induction loop) (sequential_loop_body loop)
            (sequential_loop_start loop+round*stride) (sequential_loop_limit loop) stride) FinishThread))
  | SequentialProgressFinished :
      sequential_iteration_progress iw context prefix initial loops stride P ThreadFinished.

Theorem sequential_iteration_progress_initial : forall iw context prefix initial loops stride P,
  sequential_iteration_progress iw context prefix initial loops stride P
    (ThreadRunning ReturnExit [] (sequential_prefix_region prefix loops) initial FinishThread).
Proof. intros;eapply SequentialProgressPrefix with (done:=[]);reflexivity. Qed.

Theorem sequential_owned_environment_progress : forall iw context parameters values prefix initial loops stride control,
  sequential_iteration_control_owned iw context parameters values prefix initial loops stride control ->
  sequential_iteration_progress iw context prefix initial loops stride
    (fun loop index _ env=>iteration_environment parameters values (sequential_loop_induction loop) index env) control.
Proof.
  intros iw context parameters values prefix initial loops stride control Howned;destruct Howned;
    [eapply SequentialProgressPrefix|eapply SequentialProgressBoundary|eapply SequentialProgressBody|constructor];eassumption.
Qed.

Lemma sequential_enter_progress : forall iw context prefix initial loops stride P
    done loop remaining parent round active,
  loops=done++loop::remaining -> eval_pure_prefix iw context prefix initial=Returned parent ->
  sequential_progress_initializes iw context prefix initial loops stride P ->
  0<=sequential_loop_start loop -> 0<stride -> 0<=round ->
  enter_loop iw (iteration_parent_continuation parent (sequential_loop_region remaining))
    (sequential_loop_induction loop) [] [] (sequential_loop_body loop)
    (sequential_loop_start loop+round*stride) (sequential_loop_limit loop) stride [] FinishThread=Returned active ->
  sequential_iteration_progress iw context prefix initial loops stride P active.
Proof.
  intros iw context prefix initial loops stride P done loop remaining parent round active
    Eloops Eparent Hinitial Hstart Hstride Hround E.
  unfold enter_loop in E;cbn [runtime_arguments_check] in E.
  destruct (sequential_loop_start loop+round*stride <? sequential_loop_limit loop) eqn:Eactive.
  - apply Z.ltb_lt in Eactive.
    destruct (signed_index_rangeb iw (sequential_loop_start loop+round*stride+stride)) eqn:Eupdate;[|discriminate].
    apply signed_index_rangeb_spec in Eupdate;unfold signed_index_range in Eupdate.
    assert (Hvalid:value_well_formed iw (Bits Index (sequential_loop_start loop+round*stride))).
    { unfold value_well_formed;pose proof (index_half_modulus iw);nia. }
    cbn [iteration_parent_continuation resume_environment bind_runtime_values] in E.
    unfold make_bits in E;rewrite (normalize_bits_small _ _ _ Hvalid) in E.
    destruct (bind_fresh parent (sequential_loop_induction loop)
      (ScalarBinding (Bits Index (sequential_loop_start loop+round*stride))))
      as [local|r| |r|r] eqn:Ebind;cbn [bind_execution bind_runtime_values] in E;try discriminate.
    inversion E;subst active;eapply SequentialProgressBody;
      [exact Eloops|exact Eparent|exact Hround|exact Eactive|constructor|].
    eapply Hinitial;[exact Eloops|exact Eparent|exact Hround|exact Eactive|exact Ebind].
  - unfold resume_parent in E;cbn [iteration_parent_continuation resume_environment resume_results
      resume_exit resume_types resume_region bind_runtime_values bind_execution] in E.
    inversion E;subst active;eapply SequentialProgressBoundary with (done:=done++[loop]).
    + rewrite Eloops,<-app_assoc;reflexivity.
    + exact Eparent.
Qed.

Lemma sequential_boundary_step_progress : forall iw cfg context prefix initial loops stride P
    done remaining parent memory active final,
  check_execution_context iw context=Returned tt ->
  sequential_progress_initializes iw context prefix initial loops stride P -> 0<stride<scalar_half iw Index ->
  sequential_loop_bounds iw loops -> sequential_loop_headers iw stride loops parent ->
  loops=done++remaining -> eval_pure_prefix iw context prefix initial=Returned parent ->
  step_thread iw cfg context (ThreadRunning ReturnExit [] (sequential_loop_region remaining) parent FinishThread) memory=
    Returned (active,final) ->
  sequential_iteration_progress iw context prefix initial loops stride P active.
Proof.
  intros iw cfg context prefix initial loops stride P done remaining parent memory active final
    Hcontext Hinitial Hstride Hbounds Hheaders Eloops Eparent E.
  destruct remaining as [|loop remaining].
  - unfold step_thread in E;rewrite Hcontext in E;cbn [sequential_loop_region exit_eqb lookup_bindings
      runtime_arguments_check resume_continuation bind_execution] in E.
    inversion E;subst active;constructor.
  - pose proof (sequential_iteration_loop_member _ _ _ _ Eloops) as Hin.
    destruct (Hbounds loop Hin) as [Hstart Hlimit].
    destruct (Hheaders loop Hin) as [Elower [Eupper Estep]].
    assert (Elo:lookup_scalar parent (sequential_loop_lower loop)=Returned (Bits Index (sequential_loop_start loop)))
      by (unfold lookup_scalar;rewrite Elower;reflexivity).
    assert (Ehi:lookup_scalar parent (sequential_loop_upper loop)=Returned (Bits Index (sequential_loop_limit loop)))
      by (unfold lookup_scalar;rewrite Eupper;reflexivity).
    assert (Estride:lookup_scalar parent (sequential_loop_step loop)=Returned (Bits Index stride))
      by (unfold lookup_scalar;rewrite Estep;reflexivity).
    unfold step_thread in E;rewrite Hcontext in E.
    cbn [sequential_loop_region sequential_loop_instruction bind_execution] in E.
    rewrite Elo in E;cbn [bind_execution] in E;rewrite Ehi in E;cbn [bind_execution] in E.
    rewrite Estride in E;cbn [lookup_bindings bind_execution] in E.
    unfold begin_loop in E;cbn [length resume_results Nat.eqb andb runtime_arguments_check] in E.
    destruct (scalar_arguments_check iw [Index;Index;Index]
      [Bits Index (sequential_loop_start loop);Bits Index (sequential_loop_limit loop);Bits Index stride]) eqn:Earguments;
      cbn [andb bind_execution] in E;[|discriminate].
    rewrite (signed_nonnegative_index iw (sequential_loop_start loop) Hstart),
      (signed_nonnegative_index iw (sequential_loop_limit loop) Hlimit),
      (signed_nonnegative_index iw stride ltac:(lia)) in E.
    rewrite (proj2 (Z.ltb_lt _ _) (proj1 Hstride)) in E.
    destruct (enter_loop iw _ _ _ _ _ _ _ _ _ _) as [next|r| |r|r] eqn:Eenter;
      cbn [bind_execution] in E;try discriminate;inversion E;subst active.
    replace (sequential_loop_start loop) with (sequential_loop_start loop+0*stride) in Eenter by ring.
    eapply (sequential_enter_progress iw context prefix initial loops stride P
      done loop remaining parent 0);[exact Eloops|exact Eparent|exact Hinitial|lia|lia|lia|exact Eenter].
Qed.

Theorem sequential_iteration_progress_step_preserves : forall iw cfg context prefix initial loops stride P
    control memory active final,
  check_execution_context iw context=Returned tt -> forallb pure_prefix_instruction prefix=true ->
  sequential_progress_initializes iw context prefix initial loops stride P -> 0<stride<scalar_half iw Index ->
  sequential_loop_bounds iw loops ->
  (forall parent,eval_pure_prefix iw context prefix initial=Returned parent -> sequential_loop_headers iw stride loops parent) ->
  (forall loop,In loop loops -> primitive_iteration_region (sequential_loop_body loop)) ->
  sequential_progress_preserved iw cfg context loops P ->
  sequential_iteration_progress iw context prefix initial loops stride P control ->
  step_thread iw cfg context control memory=Returned (active,final) ->
  sequential_iteration_progress iw context prefix initial loops stride P active.
Proof.
  intros iw cfg context prefix initial loops stride P control memory active final
    Hcontext Hprefix Hinitial Hstride Hbounds Hheaders Hbodies Hpreserve Howned E.
  destruct Howned as [done remaining env Ep Eenv|done remaining parent Eloops Eparent|
    done loop remaining parent suffix local round Eloops Eparent Hround Hactive Hsuffix Hlocal|].
  - destruct remaining as [|instruction rest].
    + assert (Efull:eval_pure_prefix iw context prefix initial=Returned env) by (rewrite Ep,app_nil_r;exact Eenv).
      cbn [sequential_prefix_region fold_right] in E.
      eapply sequential_boundary_step_progress with (done:=[]);
        [exact Hcontext|exact Hinitial|exact Hstride|exact Hbounds|apply Hheaders;exact Efull|reflexivity|exact Efull|exact E].
    + assert (Hpure:pure_prefix_instruction instruction=true).
      { rewrite Ep,forallb_app in Hprefix;apply Bool.andb_true_iff in Hprefix as [_ Hremaining];cbn in Hremaining.
        apply Bool.andb_true_iff in Hremaining;exact (proj1 Hremaining). }
      assert (Hprimitive:primitive_instruction instruction=true) by (destruct instruction;cbn in Hpure;try discriminate;reflexivity).
      cbn [sequential_prefix_region fold_right] in E.
      rewrite (step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner Hprimitive Hcontext),
        (pure_instruction_memory_independent _ _ _ _ _ _ _ _ Hpure) in E.
      destruct (eval_pure_instruction iw context instruction env) as [local|r| |r|r] eqn:Einstruction;
        cbn [bind_execution] in E;try discriminate;inversion E;subst active final.
      eapply SequentialProgressPrefix with (done:=done++[instruction]) (remaining:=rest).
      * rewrite Ep,<-app_assoc;reflexivity.
      * rewrite pure_prefix_append,Eenv;cbn [bind_execution eval_pure_prefix];rewrite Einstruction;reflexivity.
  - eapply sequential_boundary_step_progress;
      [exact Hcontext|exact Hinitial|exact Hstride|exact Hbounds|apply Hheaders;exact Eparent|exact Eloops|exact Eparent|exact E].
  - pose proof (sequential_iteration_loop_member _ _ _ _ Eloops) as Hin.
    destruct suffix as [kind ids|instruction following].
    + destruct (primitive_iteration_suffix_end _ _ _ (Hbodies loop Hin) Hsuffix) as [-> ->].
      unfold step_thread in E;rewrite Hcontext in E;cbn [exit_eqb lookup_bindings runtime_arguments_check
        resume_continuation iteration_resume_continuation loop_parent loop_induction loop_arguments loop_types loop_region
        loop_next_index loop_upper loop_step bind_execution] in E.
      destruct (enter_loop iw _ _ _ _ _ _ _ _ _ _) as [next|r| |r|r] eqn:Eenter;
        cbn [bind_execution] in E;try discriminate;inversion E;subst active.
      replace (sequential_loop_start loop+round*stride+stride)
        with (sequential_loop_start loop+(round+1)*stride) in Eenter by ring.
      destruct (Hbounds loop Hin) as [Hstart Hlimit].
      eapply (sequential_enter_progress iw context prefix initial loops stride P
        done loop remaining parent (round+1));[exact Eloops|exact Eparent|exact Hinitial|lia|lia|lia|exact Eenter].
    + pose proof (iteration_suffix_member _ _ _ Hsuffix) as Hmember.
      pose proof (primitive_iteration_suffix_head _ _ _ (Hbodies loop Hin) Hsuffix) as Hprimitive.
      rewrite (step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner Hprimitive Hcontext) in E.
      destruct (eval_instruction_in_context iw cfg context 0 no_nested_runner instruction local memory)
        as [[after next_memory]|r| |r|r] eqn:Estep;cbn [bind_execution] in E;try discriminate;inversion E;subst active final.
      eapply SequentialProgressBody;[exact Eloops|exact Eparent|exact Hround|exact Hactive|eapply iteration_suffix_next;exact Hsuffix|].
      eapply Hpreserve;[exact Hin|exact Hmember|exact Hlocal|exact Estep].
  - unfold step_thread in E;rewrite Hcontext in E;discriminate.
Qed.

Theorem sequential_iteration_progress_access_origin : forall iw cfg context prefix initial loops stride P
    control memory event,
  forallb pure_prefix_instruction prefix=true ->
  sequential_iteration_progress iw context prefix initial loops stride P control ->
  thread_access iw cfg context control memory=Returned (Some event) ->
  exists loop round local instruction following continuation,
    In loop loops /\ 0<=round /\ sequential_loop_start loop+round*stride<sequential_loop_limit loop /\
    P loop (sequential_loop_start loop+round*stride) (RegionDo instruction following) local /\
    iteration_instruction_in instruction (sequential_loop_body loop) /\
    control=ThreadRunning YieldExit [] (RegionDo instruction following) local continuation.
Proof.
  intros iw cfg context prefix initial loops stride P control memory event Hprefix Howned E.
  destruct Howned as [done remaining env Ep Eenv|done remaining parent Eloops Eparent|
    done loop remaining parent suffix local round Eloops Eparent Hround Hactive Hsuffix Hlocal|].
  - destruct remaining as [|instruction rest].
    + destruct loops;cbn [sequential_prefix_region sequential_loop_region sequential_loop_instruction fold_right thread_access] in E;discriminate.
    + assert (Hpure:pure_prefix_instruction instruction=true).
      { rewrite Ep,forallb_app in Hprefix;apply Bool.andb_true_iff in Hprefix as [_ Hremaining];cbn in Hremaining.
        apply Bool.andb_true_iff in Hremaining;exact (proj1 Hremaining). }
      cbn [sequential_prefix_region fold_right thread_access] in E;destruct instruction;cbn in Hpure,E;try discriminate.
  - destruct remaining;cbn [sequential_loop_region sequential_loop_instruction thread_access] in E;discriminate.
  - destruct suffix as [kind ids|instruction following];[cbn [thread_access] in E;discriminate|].
    exists loop,round,local,instruction,following,
      (ResumeLoop (iteration_resume_continuation parent (sequential_loop_region remaining)
        (sequential_loop_induction loop) (sequential_loop_body loop)
        (sequential_loop_start loop+round*stride) (sequential_loop_limit loop) stride) FinishThread).
    split;[eapply sequential_iteration_loop_member;exact Eloops|];split;[exact Hround|];split;[exact Hactive|];
      split;[exact Hlocal|];split;[eapply iteration_suffix_member;exact Hsuffix|reflexivity].
  - cbn [thread_access] in E;discriminate.
Qed.

(** Owned controls are progress for the iteration environment predicate. *)
Lemma sequential_progress_owned_environment : forall iw context parameters values prefix initial loops stride control,
  sequential_iteration_progress iw context prefix initial loops stride
    (fun loop index _ env=>iteration_environment parameters values(sequential_loop_induction loop)index env) control ->
  sequential_iteration_control_owned iw context parameters values prefix initial loops stride control.
Proof.
  intros iw context parameters values prefix initial loops stride control Hprogress;destruct Hprogress;
    [eapply SequentialOwnedPrefix|eapply SequentialOwnedBoundary|eapply SequentialOwnedBody|constructor];eassumption.
Qed.

Lemma sequential_owned_environment_initializes : forall iw context parameters values prefix initial loops stride,
  parameter_environment parameters values initial ->
  sequential_progress_initializes iw context prefix initial loops stride
    (fun loop index _ env=>iteration_environment parameters values(sequential_loop_induction loop)index env).
Proof.
  intros iw context parameters values prefix initial loops stride Hinitial done loop remaining parent round local
    Eloops Eparent Hround Hactive Ebind.
  split.
  - eapply parameter_environment_preserved;[eapply bind_fresh_preserves_existing;exact Ebind|].
    eapply parameter_environment_preserved;[eapply pure_prefix_preserves_existing;exact Eparent|exact Hinitial].
  - eapply bind_fresh_lookup;exact Ebind.
Qed.

Lemma sequential_owned_environment_preserved : forall iw cfg context parameters values loops,
  sequential_body_bindings_preserved iw cfg context loops ->
  sequential_progress_preserved iw cfg context loops
    (fun loop index _ env=>iteration_environment parameters values(sequential_loop_induction loop)index env).
Proof.
  intros iw cfg context parameters values loops Hpreserve loop index instruction following env memory after final
    Hloop Hinstruction Henv E.
  eapply iteration_environment_preserved;[eapply Hpreserve;eassumption|exact Henv].
Qed.

Theorem sequential_iteration_control_step_preserves : forall iw cfg context parameters values prefix initial loops stride
    control memory active final,
  check_execution_context iw context=Returned tt -> forallb pure_prefix_instruction prefix=true ->
  parameter_environment parameters values initial -> 0<stride<scalar_half iw Index ->
  sequential_loop_bounds iw loops ->
  (forall parent,eval_pure_prefix iw context prefix initial=Returned parent -> sequential_loop_headers iw stride loops parent) ->
  (forall loop,In loop loops -> primitive_iteration_region (sequential_loop_body loop)) ->
  sequential_body_bindings_preserved iw cfg context loops ->
  sequential_iteration_control_owned iw context parameters values prefix initial loops stride control ->
  step_thread iw cfg context control memory=Returned (active,final) ->
  sequential_iteration_control_owned iw context parameters values prefix initial loops stride active.
Proof.
  intros iw cfg context parameters values prefix initial loops stride control memory active final
    Hcontext Hprefix Hinitial Hstride Hbounds Hheaders Hbodies Hpreserve Howned E.
  apply sequential_progress_owned_environment.
  eapply sequential_iteration_progress_step_preserves;
    [exact Hcontext|exact Hprefix|eapply sequential_owned_environment_initializes;exact Hinitial|exact Hstride|exact Hbounds|
     exact Hheaders|exact Hbodies|eapply sequential_owned_environment_preserved;exact Hpreserve|
     eapply sequential_owned_environment_progress;exact Howned|exact E].
Qed.

Theorem sequential_iteration_owned_access_origin : forall iw cfg context parameters values prefix initial loops stride
    control memory event,
  forallb pure_prefix_instruction prefix=true ->
  sequential_iteration_control_owned iw context parameters values prefix initial loops stride control ->
  thread_access iw cfg context control memory=Returned (Some event) ->
  exists loop round local instruction following continuation,
    In loop loops /\ 0<=round /\ sequential_loop_start loop+round*stride<sequential_loop_limit loop /\
    iteration_environment parameters values (sequential_loop_induction loop) (sequential_loop_start loop+round*stride) local /\
    iteration_instruction_in instruction (sequential_loop_body loop) /\
    control=ThreadRunning YieldExit [] (RegionDo instruction following) local continuation.
Proof.
  intros iw cfg context parameters values prefix initial loops stride control memory event Hprefix Howned E.
  exact(sequential_iteration_progress_access_origin iw cfg context prefix initial loops stride _ control memory event
    Hprefix(sequential_owned_environment_progress _ _ _ _ _ _ _ _ _ Howned)E).
Qed.
