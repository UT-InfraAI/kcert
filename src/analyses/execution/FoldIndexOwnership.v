(** * Derived output indices through readonly serial folds.
    The enclosing prefix determines each affine output address. The fold
    frame retains those facts and returns its result in a fresh SSA binding. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence AccessEvents Trace.
From Kcert.Analyses Require Import prefix.PurePrefix execution.IterationFootprints execution.IterationControl mapping.NestedOwnership mapping.NestedIndexOwnership memory.IndexProvenance execution.StructuredBindingFrame execution.StructuredControlFrame readonly.ReadonlyRegion execution.ScopedFoldFrame mapping.OutputFoldAccess execution.FoldControlOwnership.
Import ListNotations.
Open Scope Z_scope.

Lemma output_iteration_fold_suffix : forall done suffix,
  output_iteration_regionb (fold_right RegionDo suffix done)=true -> output_iteration_regionb suffix=true.
Proof.
  induction done as [|instruction rest IH];intros suffix E;[exact E|].
  cbn in E;apply Bool.andb_true_iff in E as [_ E];apply IH;exact E.
Qed.
Inductive nested_fold_indices iw context ids prefix initial setup body : thread_control->Prop :=
  | NestedFoldIndexBase : forall control,nested_index_owned iw context ids prefix initial setup body control ->
      nested_fold_indices iw context ids prefix initial setup body control
  | NestedFoldIndexInside : forall lower upper step induction arguments initial_values results carried root following entry inner outer control,
      readonly_regionb root=true ->
      nested_index_owned iw context ids prefix initial setup body
        (ThreadRunning YieldExit [] (RegionDo (ForInstruction lower upper step induction arguments initial_values results carried root) following)
          entry (ResumeLoop inner (ResumeLoop outer FinishThread))) ->
      scoped_fold_active root (existing_bindings_preserved entry) YieldExit [] following
        (ResumeLoop inner (ResumeLoop outer FinishThread)) control ->
      nested_fold_indices iw context ids prefix initial setup body control.

Theorem nested_index_fold_resume : forall iw context ids prefix initial setup body lower upper step induction arguments initial_values results carried
    root following entry inner outer local,
  nested_index_owned iw context ids prefix initial setup body
    (ThreadRunning YieldExit [] (RegionDo (ForInstruction lower upper step induction arguments initial_values results carried root) following)
      entry (ResumeLoop inner (ResumeLoop outer FinishThread))) ->
  existing_bindings_preserved entry local ->
  nested_index_owned iw context ids prefix initial setup body
    (ThreadRunning YieldExit [] following local (ResumeLoop inner (ResumeLoop outer FinishThread))).
Proof.
  intros iw context ids prefix initial setup body lower upper step induction arguments initial_values results carried root following entry inner outer local Hentry Hframe.
  remember (ThreadRunning YieldExit [] (RegionDo (ForInstruction lower upper step induction arguments initial_values results carried root) following)
    entry (ResumeLoop inner (ResumeLoop outer FinishThread))) as control eqn:Ec in Hentry.
  destruct Hentry as [done remaining env Ep Eenv|
    done remaining parent actual row high row_stride Esetup Hparent Houtercached Hlocal|
    done remaining parent row_parent actual row high row_stride column column_high column_stride Ebody Hparent Houtercached Hrow Hcached Hlocal|
    parent actual row high row_stride Hparent Houtercached|env|];inversion Ec;subst.
  eapply (NestedIndexElement _ _ _ _ _ _ _
    (done++[ForInstruction lower upper step induction arguments initial_values results carried root]) following
    parent row_parent local row high row_stride column column_high column_stride).
  - rewrite fold_right_app;cbn;reflexivity.
  - exact Hparent.
  - exact Houtercached.
  - exact Hrow.
  - exact Hcached.
  - rewrite affine_prefix_facts_append;cbn [affine_prefix_facts affine_instruction_facts].
    eapply affine_environment_preserved;eassumption.
Qed.
Theorem nested_fold_index_result : forall iw context ids prefix initial setup body
    lower upper step induction arguments initial_values results carried root following entry inner outer control,
  readonly_regionb root=true ->
  nested_index_owned iw context ids prefix initial setup body
    (ThreadRunning YieldExit [] (RegionDo (ForInstruction lower upper step induction arguments initial_values results carried root) following)
      entry (ResumeLoop inner (ResumeLoop outer FinishThread))) ->
  scoped_fold_result root (existing_bindings_preserved entry) YieldExit [] following
    (ResumeLoop inner (ResumeLoop outer FinishThread)) control ->
  nested_fold_indices iw context ids prefix initial setup body control.
Proof.
  intros iw context ids prefix initial setup body lower upper step induction arguments initial_values results carried
    root following entry inner outer control Hread Hentry Hresult;destruct Hresult.
  - eapply NestedFoldIndexInside;eassumption.
  - apply NestedFoldIndexBase;eapply nested_index_fold_resume;eassumption.
Qed.
Theorem nested_fold_base_index_step_preserves : forall iw cfg context ids prefix initial setup body control memory active final,
  check_execution_context iw context=Returned tt -> forallb pure_prefix_instruction prefix=true ->
  forallb nested_leaf_instructionb setup=true -> output_iteration_regionb body=true ->
  affine_column_freeb (nested_row_affine ids prefix setup)=true ->
  nested_index_owned iw context ids prefix initial setup body control ->
  step_thread iw cfg context control memory=Returned (active,final) ->
  nested_fold_indices iw context ids prefix initial setup body active.
Proof.
  intros iw cfg context ids prefix initial setup body control memory active final Hcontext Hprefix Hsetup Hbody Hfree Howned E.
  pose proof Howned as Hentry.
  destruct Howned as [done remaining env Ep Eenv|
    done remaining parent local row high row_stride Esetup Hparent Houtercached Hlocal|
    done suffix parent row_parent local row high row_stride column column_high column_stride Ebody Hparent Houtercached Hrow Hcached Hlocal|
    parent local row high row_stride Hparent Houtercached|env|].
  - apply NestedFoldIndexBase;destruct remaining as [|instruction rest].
    + assert (Efull:eval_pure_prefix iw context prefix initial=Returned env) by (rewrite Ep,app_nil_r;exact Eenv).
      unfold nested_top_region,iteration_loop_region in E;cbn [fold_right] in E.
      unfold step_thread in E;rewrite Hcontext in E;cbn [bind_execution] in E.
      destruct (lookup_scalar env (nested_row_lower ids)) as [lower|r| |r|r];cbn [bind_execution] in E;try discriminate.
      destruct (lookup_scalar env (nested_row_upper ids)) as [upper|r| |r|r] eqn:Eupper;cbn [bind_execution] in E;try discriminate.
      destruct (lookup_scalar env (nested_row_step ids)) as [stride|r| |r|r];cbn [lookup_bindings bind_execution] in E;try discriminate.
      unfold begin_loop in E;cbn [length resume_results Nat.eqb andb runtime_arguments_check] in E.
      destruct (scalar_arguments_check _ _ _) eqn:Earguments;cbn [andb bind_execution] in E;[|discriminate].
      destruct lower as [lt lb|lt],upper as [ut ub|ut],stride as [st sb|st];try discriminate.
      destruct (0<?signed_bits iw Index sb);[|discriminate].
      destruct (enter_loop iw _ _ _ _ _ _ _ _ _ _) as [next|r| |r|r] eqn:Eenter;
        cbn [bind_execution] in E;try discriminate;inversion E;subst active.
      eapply nested_enter_outer_index_owned;[| |exact Eenter].
      * intros row column;unfold nested_prefix_affine.
        eapply (affine_pure_prefix_facts_sound prefix iw cfg);[apply Forall_forall;apply forallb_forall;exact Hprefix|exact Efull|].
        intros id expression Hin;contradiction.
      * exists ut,ub;split;[|reflexivity].
        unfold lookup_scalar in Eupper;destruct (env (nested_row_upper ids)) as [binding|] eqn:Ebinding;[|discriminate].
        destruct binding;try discriminate;inversion Eupper;subst;reflexivity.
    + assert (Hpure:pure_prefix_instruction instruction=true).
      { rewrite Ep,forallb_app in Hprefix;apply Bool.andb_true_iff in Hprefix as [_ Hr];cbn in Hr;
        apply Bool.andb_true_iff in Hr;exact (proj1 Hr). }
      assert (Hprimitive:primitive_instruction instruction=true) by (destruct instruction;cbn in Hpure;try discriminate;reflexivity).
      unfold nested_top_region in E;cbn [fold_right] in E.
      rewrite (step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner Hprimitive Hcontext),
        (pure_instruction_memory_independent _ _ _ _ _ _ _ _ Hpure) in E.
      destruct (eval_pure_instruction iw context instruction env) as [local|r| |r|r] eqn:Einstruction;
        cbn [bind_execution] in E;try discriminate;inversion E;subst active final.
      eapply (NestedIndexPrefix _ _ _ _ _ _ _ (done++[instruction]) rest local).
      * rewrite Ep,<-app_assoc;reflexivity.
      * rewrite pure_prefix_append,Eenv;cbn [bind_execution eval_pure_prefix];rewrite Einstruction;reflexivity.
  - apply NestedFoldIndexBase;destruct remaining as [|instruction rest].
    + unfold nested_row_region in E;cbn [fold_right] in E;unfold nested_inner_region in E.
      unfold step_thread in E;rewrite Hcontext in E;cbn [bind_execution] in E.
      destruct (lookup_scalar local (nested_column_lower ids)) as [lower|r| |r|r];cbn [bind_execution] in E;try discriminate.
      destruct (lookup_scalar local (nested_column_upper ids)) as [upper|r| |r|r] eqn:Eupper;cbn [bind_execution] in E;try discriminate.
      destruct (lookup_scalar local (nested_column_step ids)) as [stride|r| |r|r];cbn [lookup_bindings bind_execution] in E;try discriminate.
      unfold begin_loop in E;cbn [length resume_results Nat.eqb andb runtime_arguments_check] in E.
      destruct (scalar_arguments_check _ _ _) eqn:Earguments;cbn [andb bind_execution] in E;[|discriminate].
      destruct lower as [lt lb|lt],upper as [ut ub|ut],stride as [st sb|st];try discriminate.
      destruct (0<?signed_bits iw Index sb);[|discriminate].
      destruct (enter_loop iw _ _ _ _ _ _ _ _ _ _) as [next|r| |r|r] eqn:Eenter;
        cbn [bind_execution] in E;try discriminate;inversion E;subst active.
      eapply nested_enter_inner_index_owned;[exact Hparent|exact Houtercached| | |exact Hfree|exact Eenter].
      * unfold nested_row_affine;rewrite Esetup,app_nil_r;exact Hlocal.
      * exists ut,ub;split;[|reflexivity].
        unfold lookup_scalar in Eupper.
        destruct (local (nested_column_upper ids)) as [binding|] eqn:Ebinding;[|discriminate].
        destruct binding;try discriminate;inversion Eupper;subst;reflexivity.
    + assert (Hleaf:nested_leaf_instructionb instruction=true).
      { rewrite Esetup,forallb_app in Hsetup;apply Bool.andb_true_iff in Hsetup as [_ Hr];cbn in Hr;
        apply Bool.andb_true_iff in Hr;exact (proj1 Hr). }
      unfold nested_row_region in E;cbn [fold_right] in E.
      rewrite (step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner (nested_leaf_primitive _ Hleaf) Hcontext) in E.
      destruct (eval_instruction_in_context iw cfg context 0 no_nested_runner instruction local memory)
        as [[after next_memory]|r| |r|r] eqn:Estep;cbn [bind_execution] in E;try discriminate;inversion E;subst active final.
      eapply (NestedIndexRow _ _ _ _ _ _ _ (done++[instruction]) rest parent after row high row_stride).
      * rewrite Esetup,<-app_assoc;reflexivity.
      * exact Hparent.
      * exact Houtercached.
      * rewrite affine_prefix_facts_append;cbn [affine_prefix_facts].
        eapply affine_instruction_facts_sound;[unfold affine_primitiveb;rewrite Hleaf;reflexivity|exact Hlocal|exact Estep].
  - assert (Hsuffix:output_iteration_regionb suffix=true) by (eapply output_iteration_fold_suffix;rewrite <-Ebody;exact Hbody).
    destruct suffix as [kind names|instruction following].
    + apply NestedFoldIndexBase;destruct (output_iteration_end _ _ Hsuffix) as [-> ->].
      unfold step_thread in E;rewrite Hcontext in E;cbn [exit_eqb lookup_bindings runtime_arguments_check
        resume_continuation nested_inner_frame loop_parent loop_induction loop_arguments loop_types loop_region loop_next_index
        loop_upper loop_step bind_execution] in E.
      destruct (enter_loop iw _ _ _ _ _ _ _ _ _ _) as [next|r| |r|r] eqn:Eenter;
        cbn [bind_execution] in E;try discriminate;inversion E;subst active.
      eapply nested_enter_inner_index_owned;eassumption.
    + cbn in Hsuffix;apply Bool.andb_true_iff in Hsuffix as [Hleaf Hfollowing].
      destruct (primitive_instruction instruction) eqn:Hprimitive.
      * apply NestedFoldIndexBase.
        rewrite (step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner Hprimitive Hcontext) in E.
        destruct (eval_instruction_in_context iw cfg context 0 no_nested_runner instruction local memory)
          as [[after next_memory]|r| |r|r] eqn:Estep;cbn [bind_execution] in E;try discriminate;inversion E;subst active final.
        eapply (NestedIndexElement _ _ _ _ _ _ _ (done++[instruction]) following parent row_parent after row high row_stride
          column column_high column_stride).
        -- rewrite fold_right_app;cbn;exact Ebody.
        -- exact Hparent.
        -- exact Houtercached.
        -- exact Hrow.
        -- exact Hcached.
        -- rewrite affine_prefix_facts_append;cbn [affine_prefix_facts].
           eapply structured_affine_instruction_facts_sound;[exact Hlocal|exact Estep].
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
        eapply nested_fold_index_result;[exact Hleaf|exact Hentry|].
        eapply scoped_fold_begin_anchor with (parent:={|resume_exit:=YieldExit;resume_types:=[];resume_results:=results;
          resume_region:=following;resume_environment:=local|});
          [apply existing_binding_frame_property|reflexivity|reflexivity|reflexivity|apply existing_binding_frame_refl|exact Eloop].
  - apply NestedFoldIndexBase;unfold step_thread in E;rewrite Hcontext in E;cbn [exit_eqb lookup_bindings runtime_arguments_check
      resume_continuation nested_outer_frame iteration_resume loop_parent loop_induction loop_arguments loop_types loop_region loop_next_index
      loop_upper loop_step bind_execution] in E.
    destruct (enter_loop iw _ _ _ _ _ _ _ _ _ _) as [next|r| |r|r] eqn:Eenter;
      cbn [bind_execution] in E;try discriminate;inversion E;subst active.
    eapply nested_enter_outer_index_owned;eassumption.
  - apply NestedFoldIndexBase;unfold step_thread in E;rewrite Hcontext in E;cbn [exit_eqb lookup_bindings runtime_arguments_check resume_continuation bind_execution] in E.
    inversion E;subst;constructor.
  - apply NestedFoldIndexBase;unfold step_thread in E;rewrite Hcontext in E;discriminate.
Qed.

Theorem nested_fold_index_step_preserves : forall iw cfg context ids prefix initial setup body control memory active final,
  check_execution_context iw context=Returned tt -> forallb pure_prefix_instruction prefix=true ->
  forallb nested_leaf_instructionb setup=true -> output_iteration_regionb body=true ->
  affine_column_freeb (nested_row_affine ids prefix setup)=true ->
  nested_fold_indices iw context ids prefix initial setup body control -> step_thread iw cfg context control memory=Returned (active,final) ->
  nested_fold_indices iw context ids prefix initial setup body active.
Proof.
  intros iw cfg context ids prefix initial setup body control memory active final Hcontext Hprefix Hsetup Hbody Hfree Howned E;destruct Howned.
  - eapply nested_fold_base_index_step_preserves;eassumption.
  - eapply nested_fold_index_result;[exact H|exact H0|].
    eapply scoped_fold_step_frame;[apply existing_binding_frame_property|exact Hcontext|exact H1|exact E].
Qed.
