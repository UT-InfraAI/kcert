(** * Output ownership through readonly serial folds.
    The outer mapped loops retain the shared rectangular owner invariant.
    A local fold frame preserves its enclosing SSA bindings. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence AccessEvents Trace.
From Kcert.Analyses Require Import memory.RankOneAccess execution.IterationFootprints execution.IterationControl prefix.PurePrefix mapping.NestedOwnership execution.StructuredBindingFrame execution.StructuredControlFrame readonly.ReadonlyRegion execution.ScopedFoldFrame.
Import ListNotations.
Open Scope Z_scope.

Definition output_iteration_instructionb instruction := match instruction with
  | ForInstruction _ _ _ _ _ _ _ _ body=>readonly_regionb body
  | _=>nested_leaf_instructionb instruction end.
Fixpoint output_iteration_regionb region := match region with
  | RegionEnd YieldExit []=>true
  | RegionDo instruction following=>output_iteration_instructionb instruction && output_iteration_regionb following
  | _=>false end.
Lemma output_iteration_suffix : forall suffix body,
  iteration_suffix suffix body -> output_iteration_regionb body=true -> output_iteration_regionb suffix=true.
Proof. intros suffix body H;induction H;intros E;[exact E|apply IHiteration_suffix;apply Bool.andb_true_iff in E;exact (proj2 E)]. Qed.
Lemma output_iteration_end : forall kind ids,
  output_iteration_regionb (RegionEnd kind ids)=true -> kind=YieldExit /\ ids=[].
Proof. destruct kind,ids;cbn;intros;try discriminate;auto. Qed.
Lemma output_iteration_primitive : forall instruction,
  output_iteration_instructionb instruction=true -> primitive_instruction instruction=true -> nested_leaf_instructionb instruction=true.
Proof. destruct instruction;cbn;intros;try discriminate;assumption. Qed.
Theorem existing_binding_frame_property : forall env,environment_frame_property (existing_bindings_preserved env).
Proof. intros env before after Hafter Hbefore id value E;apply Hafter;apply Hbefore;exact E. Qed.
Lemma existing_binding_frame_refl : forall env,existing_bindings_preserved env env.
Proof. intros env id value E;exact E. Qed.

Inductive nested_fold_owned iw context parameters values ids prefix initial setup body ro rs co cs : thread_control->Prop :=
  | NestedFoldOwnedBase : forall control,
      nested_control_owned iw context parameters values ids prefix initial setup body ro rs co cs control ->
      nested_fold_owned iw context parameters values ids prefix initial setup body ro rs co cs control
  | NestedFoldOwnedInside : forall lower upper step induction arguments initial_values results carried root following entry inner outer control,
      readonly_regionb root=true ->
      nested_control_owned iw context parameters values ids prefix initial setup body ro rs co cs
        (ThreadRunning YieldExit [] (RegionDo (ForInstruction lower upper step induction arguments initial_values results carried root) following)
          entry (ResumeLoop inner (ResumeLoop outer FinishThread))) ->
      scoped_fold_active root (existing_bindings_preserved entry) YieldExit [] following
        (ResumeLoop inner (ResumeLoop outer FinishThread)) control ->
      nested_fold_owned iw context parameters values ids prefix initial setup body ro rs co cs control.

Theorem nested_owned_instruction_resume : forall iw context parameters values ids prefix initial setup body ro rs co cs
    instruction following entry inner outer local,
  nested_control_owned iw context parameters values ids prefix initial setup body ro rs co cs
    (ThreadRunning YieldExit [] (RegionDo instruction following) entry (ResumeLoop inner (ResumeLoop outer FinishThread))) ->
  existing_bindings_preserved entry local ->
  nested_control_owned iw context parameters values ids prefix initial setup body ro rs co cs
    (ThreadRunning YieldExit [] following local (ResumeLoop inner (ResumeLoop outer FinishThread))).
Proof.
  intros iw context parameters values ids prefix initial setup body ro rs co cs instruction following entry inner outer local Hentry Hframe.
  inversion Hentry;subst;eapply NestedOwnedElement;try eassumption.
  - eapply iteration_suffix_next;eassumption.
  - eapply nested_element_preserved;eassumption.
Qed.
Theorem nested_fold_owned_result : forall iw context parameters values ids prefix initial setup body ro rs co cs
    lower upper step induction arguments initial_values results carried root following entry inner outer control,
  readonly_regionb root=true ->
  nested_control_owned iw context parameters values ids prefix initial setup body ro rs co cs
    (ThreadRunning YieldExit [] (RegionDo (ForInstruction lower upper step induction arguments initial_values results carried root) following)
      entry (ResumeLoop inner (ResumeLoop outer FinishThread))) ->
  scoped_fold_result root (existing_bindings_preserved entry) YieldExit [] following
    (ResumeLoop inner (ResumeLoop outer FinishThread)) control ->
  nested_fold_owned iw context parameters values ids prefix initial setup body ro rs co cs control.
Proof.
  intros iw context parameters values ids prefix initial setup body ro rs co cs lower upper step induction arguments initial_values results carried
    root following entry inner outer control Hread Hentry Hresult;destruct Hresult.
  - eapply NestedFoldOwnedInside;eassumption.
  - apply NestedFoldOwnedBase;eapply nested_owned_instruction_resume;eassumption.
Qed.
Theorem nested_fold_base_step_preserves : forall iw cfg context parameters values ids prefix initial setup body ro rs co cs
    control memory active final,
  check_execution_context iw context=Returned tt -> forallb pure_prefix_instruction prefix=true ->
  forallb nested_leaf_instructionb setup=true -> output_iteration_regionb body=true ->
  parameter_environment parameters values initial -> 0<=ro<rs -> 0<rs<scalar_half iw Index ->
  0<=co<cs -> 0<cs<scalar_half iw Index ->
  (forall env,eval_pure_prefix iw context prefix initial=Returned env -> nested_mapping_environment ids ro rs co cs env) ->
  nested_control_owned iw context parameters values ids prefix initial setup body ro rs co cs control ->
  step_thread iw cfg context control memory=Returned (active,final) ->
  nested_fold_owned iw context parameters values ids prefix initial setup body ro rs co cs active.
Proof.
  intros iw cfg context parameters values ids prefix initial setup body ro rs co cs control memory active final
    Hcontext Hprefix Hsetup Hbody Hinitial Hro Hrs Hco Hcs Hmapping Howned E.
  pose proof Howned as Hentry.
  destruct Howned as [done remaining env Ep Eenv|
    remaining parent local rr high [done Esetup] Hrr Hrbound Hp Hm Hrow|
    parent row_parent suffix local rr high cr column_high Hrr Hcr Hrbound Hcbound Hp Hm Hsuffix Hrow Hlocal|
    parent local rr high Hrr Hrbound Hp Hm Hrow|env|].
  - apply NestedFoldOwnedBase;destruct remaining as [|instruction rest].
    + assert (Efull:eval_pure_prefix iw context prefix initial=Returned env).
      { rewrite Ep,app_nil_r;exact Eenv. }
      destruct (Hmapping env Efull) as [Elo [Es Hcolumns]].
      unfold nested_top_region,iteration_loop_region in E;cbn [fold_right] in E.
      unfold step_thread in E;rewrite Hcontext in E;cbn [bind_execution] in E.
      assert (Elower:lookup_scalar env (nested_row_lower ids)=Returned (Bits Index ro)) by (unfold lookup_scalar;rewrite Elo;reflexivity).
      assert (Estep:lookup_scalar env (nested_row_step ids)=Returned (Bits Index rs)) by (unfold lookup_scalar;rewrite Es;reflexivity).
      rewrite Elower in E;cbn [bind_execution] in E.
      destruct (lookup_scalar env (nested_row_upper ids)) as [upper|r| |r|r] eqn:Eupper;cbn [bind_execution] in E;try discriminate.
      rewrite Estep in E;cbn [lookup_bindings bind_execution] in E.
      unfold begin_loop in E;cbn [length resume_results Nat.eqb andb runtime_arguments_check] in E.
      destruct (scalar_arguments_check iw [Index;Index;Index] [Bits Index ro;upper;Bits Index rs]) eqn:Earguments;
        cbn [andb bind_execution] in E;[|discriminate].
      destruct upper as [ty bits|ty];cbn [bind_execution] in E;[|discriminate].
      rewrite (signed_nonnegative_index iw ro ltac:(lia)),(signed_nonnegative_index iw rs ltac:(lia)),
        (proj2 (Z.ltb_lt _ _) (proj1 Hrs)) in E.
      destruct (enter_loop iw _ _ _ _ _ _ _ _ _ _) as [next|r| |r|r] eqn:Eenter;
        cbn [bind_execution] in E;try discriminate;inversion E;subst active.
      replace ro with (ro+0*rs) in Eenter by ring.
      eapply (nested_enter_outer_owned iw context parameters values ids prefix initial setup body ro rs co cs env 0 (signed_bits iw Index bits));
        [lia|lia|lia| |apply Hmapping;exact Efull|exact Eenter].
      eapply parameter_environment_preserved;[eapply pure_prefix_preserves_existing;exact Efull|exact Hinitial].
    + assert (Hpure:pure_prefix_instruction instruction=true).
      { rewrite Ep,forallb_app in Hprefix;apply Bool.andb_true_iff in Hprefix as [_ Hr];cbn in Hr;
        apply Bool.andb_true_iff in Hr;exact (proj1 Hr). }
      assert (Hprimitive:primitive_instruction instruction=true) by (destruct instruction;cbn in Hpure;try discriminate;reflexivity).
      unfold nested_top_region in E;cbn [fold_right] in E.
      rewrite (step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner Hprimitive Hcontext),
        (pure_instruction_memory_independent _ _ _ _ _ _ _ _ Hpure) in E.
      destruct (eval_pure_instruction iw context instruction env) as [local|r| |r|r] eqn:Einstruction;
        cbn [bind_execution] in E;try discriminate;inversion E;subst active final.
      eapply (NestedOwnedPrefix _ _ _ _ _ _ _ _ _ _ _ _ _ (done++[instruction]) rest local).
      * rewrite Ep,<-app_assoc;reflexivity.
      * rewrite pure_prefix_append,Eenv;cbn [bind_execution eval_pure_prefix];rewrite Einstruction;reflexivity.
  - apply NestedFoldOwnedBase;destruct remaining as [|instruction rest].
    + unfold nested_row_region in E;cbn [fold_right] in E;unfold nested_inner_region in E.
      unfold step_thread in E;rewrite Hcontext in E;cbn [bind_execution] in E.
      destruct Hrow as [Hparameters [Hmap Hindex]].
      destruct Hmap as [Hlower [Hstep [Elo Es]]].
      assert (Elower:lookup_scalar local (nested_column_lower ids)=Returned (Bits Index co)) by (unfold lookup_scalar;rewrite Elo;reflexivity).
      assert (Estep:lookup_scalar local (nested_column_step ids)=Returned (Bits Index cs)) by (unfold lookup_scalar;rewrite Es;reflexivity).
      rewrite Elower in E;cbn [bind_execution] in E.
      destruct (lookup_scalar local (nested_column_upper ids)) as [upper|r| |r|r] eqn:Eupper;cbn [bind_execution] in E;try discriminate.
      rewrite Estep in E;cbn [lookup_bindings bind_execution] in E.
      unfold begin_loop in E;cbn [length resume_results Nat.eqb andb runtime_arguments_check] in E.
      destruct (scalar_arguments_check iw [Index;Index;Index] [Bits Index co;upper;Bits Index cs]) eqn:Earguments;
        cbn [andb bind_execution] in E;[|discriminate].
      destruct upper as [ty bits|ty];cbn [bind_execution] in E;[|discriminate].
      rewrite (signed_nonnegative_index iw co ltac:(lia)),(signed_nonnegative_index iw cs ltac:(lia)),
        (proj2 (Z.ltb_lt _ _) (proj1 Hcs)) in E.
      destruct (enter_loop iw _ _ _ _ _ _ _ _ _ _) as [next|r| |r|r] eqn:Eenter;
        cbn [bind_execution] in E;try discriminate;inversion E;subst active.
      replace co with (co+0*cs) in Eenter by ring.
      eapply (nested_enter_inner_owned iw context parameters values ids prefix initial setup body ro rs co cs parent local rr high 0 (signed_bits iw Index bits));
        [lia|lia|exact Hrr|lia|exact Hrbound|exact Hp|exact Hm| |exact Eenter].
      repeat split;assumption.
    + assert (Hleaf:nested_leaf_instructionb instruction=true).
      { rewrite Esetup,forallb_app in Hsetup;apply Bool.andb_true_iff in Hsetup as [_ Hr];cbn in Hr;
        apply Bool.andb_true_iff in Hr;exact (proj1 Hr). }
      unfold nested_row_region in E;cbn [fold_right] in E.
      rewrite (step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner (nested_leaf_primitive _ Hleaf) Hcontext) in E.
      destruct (eval_instruction_in_context iw cfg context 0 no_nested_runner instruction local memory)
        as [[after next_memory]|r| |r|r] eqn:Estep;cbn [bind_execution] in E;try discriminate;inversion E;subst active final.
      eapply NestedOwnedRow;try eassumption.
      * exists (done++[instruction]);rewrite Esetup,<-app_assoc;reflexivity.
      * eapply nested_row_preserved;[eapply nested_leaf_preserves_existing;[exact Hleaf|exact Estep]|exact Hrow].
  - pose proof (output_iteration_suffix _ _ Hsuffix Hbody) as Hleafsuffix.
    destruct suffix as [kind names|instruction following].
    + apply NestedFoldOwnedBase;destruct (output_iteration_end _ _ Hleafsuffix) as [-> ->].
      unfold step_thread in E;rewrite Hcontext in E;cbn [exit_eqb lookup_bindings runtime_arguments_check
        resume_continuation nested_inner_frame loop_parent loop_induction loop_arguments loop_types loop_region loop_next_index
        loop_upper loop_step bind_execution] in E.
      destruct (enter_loop iw _ _ _ _ _ _ _ _ _ _) as [next|r| |r|r] eqn:Eenter;
        cbn [bind_execution] in E;try discriminate;inversion E;subst active.
      replace (co+cr*cs+cs) with (co+(cr+1)*cs) in Eenter by ring.
      eapply (nested_enter_inner_owned iw context parameters values ids prefix initial setup body ro rs co cs parent row_parent rr high (cr+1) column_high);
        [lia|lia|exact Hrr|lia|exact Hrbound|exact Hp|exact Hm|exact Hrow|exact Eenter].
    + cbn in Hleafsuffix;apply Bool.andb_true_iff in Hleafsuffix as [Hleaf Hfollowing].
      destruct (primitive_instruction instruction) eqn:Hprimitive.
      * apply NestedFoldOwnedBase.
        pose proof (output_iteration_primitive _ Hleaf Hprimitive) as Hplain.
        rewrite (step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner Hprimitive Hcontext) in E.
        destruct (eval_instruction_in_context iw cfg context 0 no_nested_runner instruction local memory)
          as [[after next_memory]|r| |r|r] eqn:Estep;cbn [bind_execution] in E;try discriminate;inversion E;subst active final.
        eapply NestedOwnedElement;try eassumption.
        -- eapply iteration_suffix_next;exact Hsuffix.
        -- eapply nested_element_preserved;[eapply structured_instruction_preserves_existing;exact Estep|exact Hlocal].
      * destruct instruction as [result operation operands|result view indices|view value indices|
          result view dimension|result source ty|result source offsets sizes steps ty|
          result operation operands|operation operands|condition results branch_types yes no|
          lower upper step induction arguments initial_values results carried root|result operation operands|name];
          cbn [primitive_instruction output_iteration_instructionb nested_leaf_instructionb] in Hprimitive,Hleaf;try discriminate.
        unfold step_thread in E;rewrite Hcontext in E;cbn [bind_execution] in E.
        destruct (lookup_scalar local lower) as [lo|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
        destruct (lookup_scalar local upper) as [hi|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
        destruct (lookup_scalar local step) as [delta|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
        destruct (lookup_bindings local initial_values) as [carried_values|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
        destruct (begin_loop _ _ _ _ _ _ _ _ _ _ _) as [next|reason| |reason|reason] eqn:Eloop;
          cbn [bind_execution] in E;try discriminate;inversion E;subst active.
        eapply nested_fold_owned_result;[exact Hleaf|exact Hentry|].
        eapply scoped_fold_begin_anchor with (parent:={|resume_exit:=YieldExit;resume_types:=[];resume_results:=results;
          resume_region:=following;resume_environment:=local|});
          [apply existing_binding_frame_property|reflexivity|reflexivity|reflexivity|apply existing_binding_frame_refl|exact Eloop].
  - apply NestedFoldOwnedBase;unfold step_thread in E;rewrite Hcontext in E;cbn [exit_eqb lookup_bindings runtime_arguments_check
      resume_continuation nested_outer_frame iteration_resume loop_parent loop_induction loop_arguments loop_types loop_region loop_next_index
      loop_upper loop_step bind_execution] in E.
    destruct (enter_loop iw _ _ _ _ _ _ _ _ _ _) as [next|r| |r|r] eqn:Eenter;
      cbn [bind_execution] in E;try discriminate;inversion E;subst active.
    replace (ro+rr*rs+rs) with (ro+(rr+1)*rs) in Eenter by ring.
    eapply (nested_enter_outer_owned iw context parameters values ids prefix initial setup body ro rs co cs parent (rr+1) high);
      [lia|lia|lia|exact Hp|exact Hm|exact Eenter].
  - apply NestedFoldOwnedBase;unfold step_thread in E;rewrite Hcontext in E;cbn [exit_eqb lookup_bindings runtime_arguments_check resume_continuation bind_execution] in E.
    inversion E;subst;constructor.
  - apply NestedFoldOwnedBase;unfold step_thread in E;rewrite Hcontext in E;discriminate.
Qed.

Theorem nested_fold_owned_step_preserves : forall iw cfg context parameters values ids prefix initial setup body ro rs co cs
    control memory active final,
  check_execution_context iw context=Returned tt -> forallb pure_prefix_instruction prefix=true ->
  forallb nested_leaf_instructionb setup=true -> output_iteration_regionb body=true ->
  parameter_environment parameters values initial -> 0<=ro<rs -> 0<rs<scalar_half iw Index -> 0<=co<cs -> 0<cs<scalar_half iw Index ->
  (forall env,eval_pure_prefix iw context prefix initial=Returned env -> nested_mapping_environment ids ro rs co cs env) ->
  nested_fold_owned iw context parameters values ids prefix initial setup body ro rs co cs control ->
  step_thread iw cfg context control memory=Returned (active,final) ->
  nested_fold_owned iw context parameters values ids prefix initial setup body ro rs co cs active.
Proof.
  intros iw cfg context parameters values ids prefix initial setup body ro rs co cs control memory active final
    Hcontext Hprefix Hsetup Hbody Hinitial Hro Hrs Hco Hcs Hmapping Howned E;destruct Howned.
  - eapply nested_fold_base_step_preserves;eassumption.
  - eapply nested_fold_owned_result;[exact H|exact H0|].
    eapply scoped_fold_step_frame;[apply existing_binding_frame_property|exact Hcontext|exact H1|exact E].
Qed.
