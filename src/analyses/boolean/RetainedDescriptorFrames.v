(** Existing descriptor predicates survive structured execution with retained barriers. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding RuntimeTypes Structured RuntimeStructured StructuredIR RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep ThreadCorrespondence FixedViews.
Import ListNotations.
Fixpoint retained_fixed_views_region region : bool := match region with
  | RegionEnd _ _=>true | RegionDo instruction next=>retained_fixed_views_instruction instruction && retained_fixed_views_region next end
with retained_fixed_views_instruction instruction : bool := match instruction with
  | CastInstruction _ _ _ | SubViewInstruction _ _ _ _ _ _=>false
  | IfInstruction _ _ _ yes no=>retained_fixed_views_region yes && retained_fixed_views_region no
  | ForInstruction _ _ _ _ _ _ _ _ body=>retained_fixed_views_region body | _=>true end.

Definition retained_resume_views P parent : Prop :=
  retained_fixed_views_region (resume_region parent)=true /\ environment_views P (resume_environment parent).

Fixpoint retained_continuation_views P continuation : Prop := match continuation with
  | FinishThread=>True
  | ResumeBranch parent rest=>retained_resume_views P parent /\ retained_continuation_views P rest
  | ResumeLoop loop rest=>retained_resume_views P (loop_parent loop) /\ retained_fixed_views_region (loop_region loop)=true /\ retained_continuation_views P rest end.

Definition retained_control_views P control : Prop := match control with
  | ThreadFinished=>True
  | ThreadRunning _ _ region env continuation=>retained_fixed_views_region region=true /\ environment_views P env /\ retained_continuation_views P continuation end.

Lemma retained_resume_parent_views : forall P parent continuation values next,
  retained_resume_views P parent -> retained_continuation_views P continuation -> Forall (binding_views P) values ->
  resume_parent parent continuation values=Returned next -> retained_control_views P next.
Proof.
  intros P parent continuation values next [Hr He] Hk Hv E;unfold resume_parent in E.
  destruct (bind_runtime_values _ _ _) as [local|r| |r|r] eqn:Eb;cbn [bind_execution] in E;try discriminate.
  inversion E;subst;split;[exact Hr|];split;[eapply bind_runtime_values_views;eassumption|exact Hk].
Qed.

Lemma retained_enter_loop_views : forall P iw parent induction arguments types body iv upper step values continuation next,
  retained_resume_views P parent -> retained_fixed_views_region body=true -> retained_continuation_views P continuation -> Forall (binding_views P) values ->
  enter_loop iw parent induction arguments types body iv upper step values continuation=Returned next -> retained_control_views P next.
Proof.
  intros P iw parent induction arguments types body iv upper step values continuation next Hp Hb Hk Hv E.
  unfold enter_loop in E;destruct (runtime_arguments_check iw types values);[|discriminate].
  destruct (iv <? upper)%Z.
  - destruct (signed_index_rangeb iw (iv+step));[|discriminate].
    destruct (bind_runtime_values _ _ _) as [local|r| |r|r] eqn:Eb;cbn [bind_execution] in E;try discriminate.
    inversion E;subst;split;[exact Hb|];split.
    + eapply bind_runtime_values_views;[exact (proj2 Hp)| |exact Eb].
      constructor;[exact I|exact Hv].
    + change (retained_resume_views P parent /\ retained_fixed_views_region body=true /\ retained_continuation_views P continuation);auto.
  - eapply retained_resume_parent_views;eassumption.
Qed.

Lemma retained_resume_continuation_views : forall P iw continuation values next,
  retained_continuation_views P continuation -> Forall (binding_views P) values ->
  resume_continuation iw continuation values=Returned next -> retained_control_views P next.
Proof.
  intros P iw [|parent rest|loop rest] values next Hk Hv E;cbn [resume_continuation] in E;cbn [retained_continuation_views] in Hk.
  - destruct values;[inversion E;exact I|discriminate].
  - eapply retained_resume_parent_views;[exact (proj1 Hk)|exact (proj2 Hk)|exact Hv|exact E].
  - eapply retained_enter_loop_views;[exact (proj1 Hk)|exact (proj1 (proj2 Hk))|exact (proj2 (proj2 Hk))|exact Hv|exact E].
Qed.

Lemma retained_begin_loop_views : forall P iw parent induction arguments types body lower upper step values continuation next,
  retained_resume_views P parent -> retained_fixed_views_region body=true -> retained_continuation_views P continuation -> Forall (binding_views P) values ->
  begin_loop iw parent induction arguments types body lower upper step values continuation=Returned next -> retained_control_views P next.
Proof.
  intros P iw parent induction arguments types body lower upper step values continuation next Hp Hb Hk Hv E.
  unfold begin_loop in E;destruct (Nat.eqb (List.length arguments) (List.length types) && Nat.eqb (List.length (resume_results parent)) (List.length types));[|discriminate].
  destruct (scalar_arguments_check iw [Index;Index;Index] [lower;upper;step] && runtime_arguments_check iw types values);[|discriminate].
  destruct lower,upper,step;try discriminate;destruct (0 <? signed_bits iw Index bits1)%Z;[|discriminate].
  eapply retained_enter_loop_views;eassumption.
Qed.

Lemma retained_begin_branch_views : forall P iw parent types yes no condition env continuation next,
  retained_resume_views P parent -> retained_fixed_views_region yes=true -> retained_fixed_views_region no=true -> environment_views P env -> retained_continuation_views P continuation ->
  begin_branch iw parent types yes no condition env continuation=Returned next -> retained_control_views P next.
Proof.
  intros P iw parent types yes no condition env continuation next Hp Hy Hn He Hk E.
  unfold begin_branch in E;destruct (scalar_arguments_check iw [Integer W1] [condition]);[|discriminate].
  destruct condition;[|discriminate];inversion E;subst;split.
  - destruct (bits =? 0)%Z;assumption.
  - split;[exact He|change (retained_resume_views P parent /\ retained_continuation_views P continuation);auto].
Qed.

Lemma retained_fixed_views_primitive_environment : forall P iw cfg context fuel run instruction env memory local next_memory,
  primitive_instruction instruction=true -> retained_fixed_views_instruction instruction=true -> environment_views P env ->
  eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,next_memory) -> environment_views P local.
Proof.
  intros P iw cfg context fuel run instruction env memory local next_memory Hprimitive Hfixed Henv E.
  destruct instruction;cbn [primitive_instruction] in Hprimitive;cbn [retained_fixed_views_instruction] in Hfixed;try discriminate.
  all:unfold eval_instruction_in_context in E;
    destruct (check_execution_context iw context) as [[]|r| |r|r];cbn [bind_execution] in E;try discriminate.
  all:try (destruct context;[discriminate|]).
  all:repeat match type of E with
    | context [bind_execution ?outcome ?callback]=>let Eq:=fresh "Eoperation" in
        let payload:=fresh "payload" in let reason:=fresh "reason" in
        destruct outcome as [payload|reason| |reason|reason] eqn:Eq;cbn [bind_execution] in E;try discriminate
    end.
  all:inversion E;subst.
  all:try exact Henv.
  all:eapply bind_fresh_views;[exact Henv| |eassumption];try exact I.
  all: first [eapply runtime_load_views;eassumption | eapply floating_result_views;eassumption].
Qed.

Theorem retained_step_thread_views : forall P iw cfg context control memory next next_memory,
  retained_control_views P control -> step_thread iw cfg context control memory=Returned (next,next_memory) -> retained_control_views P next.
Proof.
  intros P iw cfg context [expected types region env continuation|] memory next next_memory Hviews E.
  2:{ unfold step_thread in E;destruct (check_execution_context iw context) as [[]|r| |r|r];discriminate. }
  destruct Hviews as [Hr [He Hk]].
  destruct (check_execution_context iw context) as [[]|r| |r|r] eqn:Ec.
  2-5:unfold step_thread in E;rewrite Ec in E;discriminate.
  destruct region as [kind ids|instruction following].
  - unfold step_thread in E;rewrite Ec in E;cbn [bind_execution] in E.
    destruct (exit_eqb kind expected);[|discriminate].
    destruct (lookup_bindings env ids) as [values|r| |r|r] eqn:Ev;cbn [bind_execution] in E;try discriminate.
    destruct (runtime_arguments_check iw types values);[|discriminate].
    destruct (resume_continuation iw continuation values) as [active|r| |r|r] eqn:Er;cbn [bind_execution] in E;try discriminate.
    inversion E;subst;eapply retained_resume_continuation_views;[exact Hk|eapply lookup_bindings_views;eassumption|exact Er].
  - cbn [retained_fixed_views_region] in Hr;apply Bool.andb_true_iff in Hr as [Hi Hfollowing].
    destruct (primitive_instruction instruction) eqn:Ep.
    + rewrite (step_thread_primitive_correspondence iw cfg context expected types instruction following env continuation memory 0 no_nested_runner Ep Ec) in E.
      destruct (eval_instruction_in_context _ _ _ _ _ _ _ _) as [[local after]|r| |r|r] eqn:Ei;cbn [bind_execution] in E;try discriminate.
      inversion E;subst;split;[exact Hfollowing|];split;[eapply retained_fixed_views_primitive_environment;eassumption|exact Hk].
    + unfold step_thread in E;rewrite Ec in E;cbn [bind_execution] in E.
      destruct instruction;cbn [primitive_instruction] in Ep;try discriminate.
      * apply Bool.andb_true_iff in Hi as [Hy Hn].
        destruct (lookup_scalar env condition) as [value|r| |r|r];cbn [bind_execution] in E;try discriminate.
        destruct (begin_branch _ _ _ _ _ _ _ _) as [active|r| |r|r] eqn:Eb;cbn [bind_execution] in E;try discriminate.
        inversion E;subst;eapply retained_begin_branch_views;[ |exact Hy|exact Hn|exact He|exact Hk|exact Eb].
        split;[exact Hfollowing|exact He].
      * destruct (lookup_scalar env lower) as [lo|r| |r|r];cbn [bind_execution] in E;try discriminate.
        destruct (lookup_scalar env upper) as [hi|r| |r|r];cbn [bind_execution] in E;try discriminate.
        destruct (lookup_scalar env step) as [delta|r| |r|r];cbn [bind_execution] in E;try discriminate.
        destruct (lookup_bindings env initial) as [values|r| |r|r] eqn:Ev;cbn [bind_execution] in E;try discriminate.
        destruct (begin_loop _ _ _ _ _ _ _ _ _ _ _) as [active|r| |r|r] eqn:Eb;cbn [bind_execution] in E;try discriminate.
        inversion E;subst;eapply retained_begin_loop_views;[ |exact Hi|exact Hk| |exact Eb].
        -- split;[exact Hfollowing|exact He].
        -- eapply lookup_bindings_views;eassumption.
Qed.

Theorem retained_thread_execution_views : forall P iw cfg context control memory next next_memory,
  thread_execution iw cfg context control memory next next_memory -> retained_control_views P control -> retained_control_views P next.
Proof. intros P iw cfg context control memory next next_memory E;induction E;intros Hviews;[exact Hviews|apply IHE;eapply retained_step_thread_views;eassumption]. Qed.
