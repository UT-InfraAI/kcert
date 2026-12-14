(** * Affine index evidence in both saved loop frames.
    Each running leaf prefix carries the facts derived from that exact prefix.
    Inner iterations restore the checked row environment. Outer iterations
    restore the checked source-prefix environment. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence AccessEvents Trace.
From Kcert.Analyses Require Import prefix.PurePrefix execution.IterationControl mapping.NestedOwnership memory.IndexProvenance.
Import ListNotations.
Open Scope Z_scope.

Definition nested_prefix_affine prefix := affine_prefix_facts [] prefix.
Definition nested_row_seed ids prefix := (nested_row_induction ids,affine_row_index)::nested_prefix_affine prefix.
Definition nested_row_affine ids prefix setup := affine_prefix_facts (nested_row_seed ids prefix) setup.
Definition nested_column_seed ids prefix setup :=
  (nested_column_induction ids,affine_column_index)::nested_row_affine ids prefix setup.
Definition nested_prefix_affine_models iw prefix env :=
  forall row column,affine_environment_models iw row column (nested_prefix_affine prefix) env.

Lemma affine_prefix_facts_append : forall first second facts,
  affine_prefix_facts facts (first++second)=affine_prefix_facts (affine_prefix_facts facts first) second.
Proof. induction first;intros;cbn;[reflexivity|apply IHfirst]. Qed.
Lemma nested_leaf_fold_suffix : forall done suffix,
  nested_leaf_regionb (fold_right RegionDo suffix done)=true -> nested_leaf_regionb suffix=true.
Proof.
  induction done as [|instruction rest IH];intros suffix E;[exact E|].
  cbn in E;apply Bool.andb_true_iff in E as [_ E];apply IH;exact E.
Qed.

Definition nested_cached_row_bound iw ids env high :=
  exists ty raw,env (nested_row_upper ids)=Some (ScalarBinding (Bits ty raw)) /\ high=signed_bits iw Index raw.
Definition nested_cached_column_bound iw ids env high :=
  exists ty raw,env (nested_column_upper ids)=Some (ScalarBinding (Bits ty raw)) /\ high=signed_bits iw Index raw.

Inductive nested_index_owned iw context ids prefix initial setup body : thread_control->Prop :=
  | NestedIndexPrefix : forall done remaining env,
      prefix=done++remaining -> eval_pure_prefix iw context done initial=Returned env ->
      nested_index_owned iw context ids prefix initial setup body
        (ThreadRunning ReturnExit [] (nested_top_region ids remaining setup body) env FinishThread)
  | NestedIndexRow : forall done remaining parent local row high row_stride,
      setup=done++remaining -> nested_prefix_affine_models iw prefix parent ->
      nested_cached_row_bound iw ids parent high ->
      affine_environment_models iw row 0 (affine_prefix_facts (nested_row_seed ids prefix) done) local ->
      nested_index_owned iw context ids prefix initial setup body
        (ThreadRunning YieldExit [] (nested_row_region ids remaining body) local
          (ResumeLoop (nested_outer_frame ids setup body parent row high row_stride) FinishThread))
  | NestedIndexElement : forall done suffix parent row_parent local row high row_stride column column_high column_stride,
      body=fold_right RegionDo suffix done -> nested_prefix_affine_models iw prefix parent ->
      nested_cached_row_bound iw ids parent high ->
      affine_environment_models iw row 0 (nested_row_affine ids prefix setup) row_parent ->
      nested_cached_column_bound iw ids row_parent column_high ->
      affine_environment_models iw row column (affine_prefix_facts (nested_column_seed ids prefix setup) done) local ->
      nested_index_owned iw context ids prefix initial setup body
        (ThreadRunning YieldExit [] suffix local
          (ResumeLoop (nested_inner_frame ids body row_parent column column_high column_stride)
            (ResumeLoop (nested_outer_frame ids setup body parent row high row_stride) FinishThread)))
  | NestedIndexRowYield : forall parent local row high row_stride,
      nested_prefix_affine_models iw prefix parent -> nested_cached_row_bound iw ids parent high ->
      nested_index_owned iw context ids prefix initial setup body
        (ThreadRunning YieldExit [] (RegionEnd YieldExit []) local
          (ResumeLoop (nested_outer_frame ids setup body parent row high row_stride) FinishThread))
  | NestedIndexReturn : forall env,
      nested_index_owned iw context ids prefix initial setup body
        (ThreadRunning ReturnExit [] (RegionEnd ReturnExit []) env FinishThread)
  | NestedIndexFinished : nested_index_owned iw context ids prefix initial setup body ThreadFinished.

Lemma nested_enter_outer_index_owned : forall iw context ids prefix initial setup body parent row high stride active,
  nested_prefix_affine_models iw prefix parent -> nested_cached_row_bound iw ids parent high ->
  enter_loop iw (iteration_parent parent) (nested_row_induction ids) [] [] (nested_row_region ids setup body)
    row high stride [] FinishThread=Returned active ->
  nested_index_owned iw context ids prefix initial setup body active.
Proof.
  intros iw context ids prefix initial setup body parent row high stride active Hparent Houtercached E.
  unfold enter_loop in E;cbn [runtime_arguments_check] in E.
  destruct (row<?high) eqn:Eactive.
  - destruct (signed_index_rangeb iw (row+stride));[|discriminate].
    cbn [iteration_parent resume_environment bind_runtime_values] in E.
    destruct (bind_fresh parent (nested_row_induction ids) (ScalarBinding (make_bits iw Index row)))
      as [local|r| |r|r] eqn:Ebind;cbn [bind_execution bind_runtime_values] in E;try discriminate.
    inversion E;subst active;eapply (NestedIndexRow _ _ _ _ _ _ _ [] setup parent local row high stride).
    + reflexivity.
    + exact Hparent.
    + exact Houtercached.
    + cbn [affine_prefix_facts];unfold nested_row_seed.
      eapply affine_bind_seed_sound;[apply Hparent|].
      rewrite affine_value_row;exact Ebind.
  - cbn [resume_continuation iteration_parent resume_exit resume_types resume_results resume_region
      resume_environment bind_runtime_values bind_execution] in E.
    inversion E;subst;constructor.
Qed.
Lemma nested_enter_inner_index_owned : forall iw context ids prefix initial setup body parent row_parent row high row_stride
    column column_high column_stride active,
  nested_prefix_affine_models iw prefix parent -> nested_cached_row_bound iw ids parent high ->
  affine_environment_models iw row 0 (nested_row_affine ids prefix setup) row_parent ->
  nested_cached_column_bound iw ids row_parent column_high ->
  affine_column_freeb (nested_row_affine ids prefix setup)=true ->
  enter_loop iw (nested_inner_parent row_parent) (nested_column_induction ids) [] [] body
    column column_high column_stride []
    (ResumeLoop (nested_outer_frame ids setup body parent row high row_stride) FinishThread)=Returned active ->
  nested_index_owned iw context ids prefix initial setup body active.
Proof.
  intros iw context ids prefix initial setup body parent row_parent row high row_stride column column_high column_stride active
    Hparent Houtercached Hrow Hcached Hfree E.
  unfold enter_loop in E;cbn [runtime_arguments_check] in E.
  destruct (column<?column_high).
  - destruct (signed_index_rangeb iw (column+column_stride));[|discriminate].
    cbn [nested_inner_parent resume_environment bind_runtime_values] in E.
    destruct (bind_fresh row_parent (nested_column_induction ids) (ScalarBinding (make_bits iw Index column)))
      as [local|r| |r|r] eqn:Ebind;cbn [bind_execution bind_runtime_values] in E;try discriminate.
    inversion E;subst active;eapply (NestedIndexElement _ _ _ _ _ _ _ [] body parent row_parent local row high row_stride
      column column_high column_stride).
    + reflexivity.
    + exact Hparent.
    + exact Houtercached.
    + exact Hrow.
    + exact Hcached.
    + cbn [affine_prefix_facts];unfold nested_column_seed.
      eapply affine_bind_seed_sound;[eapply affine_column_free_rebind;eassumption|].
      rewrite affine_value_column;exact Ebind.
  - cbn [resume_continuation nested_inner_parent resume_exit resume_types resume_results resume_region
      resume_environment bind_runtime_values bind_execution] in E.
    inversion E;subst;eapply NestedIndexRowYield;[exact Hparent|exact Houtercached].
Qed.

Theorem nested_index_step_preserves : forall iw cfg context ids prefix initial setup body control memory active final,
  check_execution_context iw context=Returned tt -> forallb pure_prefix_instruction prefix=true ->
  forallb nested_leaf_instructionb setup=true -> nested_leaf_regionb body=true ->
  affine_column_freeb (nested_row_affine ids prefix setup)=true ->
  nested_index_owned iw context ids prefix initial setup body control ->
  step_thread iw cfg context control memory=Returned (active,final) ->
  nested_index_owned iw context ids prefix initial setup body active.
Proof.
  intros iw cfg context ids prefix initial setup body control memory active final Hcontext Hprefix Hsetup Hbody Hfree Howned E.
  destruct Howned as [done remaining env Ep Eenv|
    done remaining parent local row high row_stride Esetup Hparent Houtercached Hlocal|
    done suffix parent row_parent local row high row_stride column column_high column_stride Ebody Hparent Houtercached Hrow Hcached Hlocal|
    parent local row high row_stride Hparent Houtercached|env|].
  - destruct remaining as [|instruction rest].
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
  - destruct remaining as [|instruction rest].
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
  - assert (Hsuffix:nested_leaf_regionb suffix=true) by (eapply nested_leaf_fold_suffix;rewrite <-Ebody;exact Hbody).
    destruct suffix as [kind names|instruction following].
    + destruct (nested_leaf_end _ _ Hsuffix) as [-> ->].
      unfold step_thread in E;rewrite Hcontext in E;cbn [exit_eqb lookup_bindings runtime_arguments_check
        resume_continuation nested_inner_frame loop_parent loop_induction loop_arguments loop_types loop_region loop_next_index
        loop_upper loop_step bind_execution] in E.
      destruct (enter_loop iw _ _ _ _ _ _ _ _ _ _) as [next|r| |r|r] eqn:Eenter;
        cbn [bind_execution] in E;try discriminate;inversion E;subst active.
      eapply nested_enter_inner_index_owned;eassumption.
    + cbn in Hsuffix;apply Bool.andb_true_iff in Hsuffix as [Hleaf Hfollowing].
      rewrite (step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner (nested_leaf_primitive _ Hleaf) Hcontext) in E.
      destruct (eval_instruction_in_context iw cfg context 0 no_nested_runner instruction local memory)
        as [[after next_memory]|r| |r|r] eqn:Estep;cbn [bind_execution] in E;try discriminate;inversion E;subst active final.
      eapply (NestedIndexElement _ _ _ _ _ _ _ (done++[instruction]) following parent row_parent after row high row_stride
        column column_high column_stride).
      * rewrite fold_right_app;cbn;exact Ebody.
      * exact Hparent.
      * exact Houtercached.
      * exact Hrow.
      * exact Hcached.
      * rewrite affine_prefix_facts_append;cbn [affine_prefix_facts].
        eapply affine_instruction_facts_sound;[unfold affine_primitiveb;rewrite Hleaf;reflexivity|exact Hlocal|exact Estep].
  - unfold step_thread in E;rewrite Hcontext in E;cbn [exit_eqb lookup_bindings runtime_arguments_check
      resume_continuation nested_outer_frame iteration_resume loop_parent loop_induction loop_arguments loop_types loop_region loop_next_index
      loop_upper loop_step bind_execution] in E.
    destruct (enter_loop iw _ _ _ _ _ _ _ _ _ _) as [next|r| |r|r] eqn:Eenter;
      cbn [bind_execution] in E;try discriminate;inversion E;subst active.
    eapply nested_enter_outer_index_owned;eassumption.
  - unfold step_thread in E;rewrite Hcontext in E;cbn [exit_eqb lookup_bindings runtime_arguments_check resume_continuation bind_execution] in E.
    inversion E;subst;constructor.
  - unfold step_thread in E;rewrite Hcontext in E;discriminate.
Qed.

Theorem nested_index_execution_preserves : forall iw cfg context ids prefix initial setup body control memory active final,
  check_execution_context iw context=Returned tt -> forallb pure_prefix_instruction prefix=true ->
  forallb nested_leaf_instructionb setup=true -> nested_leaf_regionb body=true ->
  affine_column_freeb (nested_row_affine ids prefix setup)=true ->
  nested_index_owned iw context ids prefix initial setup body control ->
  thread_execution iw cfg context control memory active final ->
  nested_index_owned iw context ids prefix initial setup body active.
Proof.
  intros iw cfg context ids prefix initial setup body control memory active final Hcontext Hprefix Hsetup Hbody Hfree Howned Hrun.
  revert Howned;induction Hrun;intros Howned;[exact Howned|].
  apply IHHrun;eapply nested_index_step_preserves;eassumption.
Qed.

Theorem nested_active_element_affine_facts : forall iw context ids prefix initial setup body suffix local inner outer,
  nested_index_owned iw context ids prefix initial setup body
    (ThreadRunning YieldExit [] suffix local (ResumeLoop inner (ResumeLoop outer FinishThread))) ->
  exists done row column row_parent,
    body=fold_right RegionDo suffix done /\
    row=loop_next_index outer-loop_step outer /\ column=loop_next_index inner-loop_step inner /\
    affine_environment_models iw row 0 (nested_row_affine ids prefix setup) row_parent /\
    nested_cached_column_bound iw ids row_parent (loop_upper inner) /\
    affine_environment_models iw row column (affine_prefix_facts (nested_column_seed ids prefix setup) done) local.
Proof.
  intros iw context ids prefix initial setup body suffix local inner outer Howned.
  remember (ThreadRunning YieldExit [] suffix local (ResumeLoop inner (ResumeLoop outer FinishThread))) as control eqn:Ec in Howned.
  destruct Howned as [done remaining env Ep Eenv|
    done remaining parent actual row high row_stride Esetup Hparent Houtercached Hlocal|
    done remaining parent row_parent actual row high row_stride column column_high column_stride Ebody Hparent Houtercached Hrow Hcached Hlocal|
    parent actual row high row_stride Hparent Houtercached|env|];inversion Ec;subst.
  exists done,row,column,row_parent;split;[reflexivity|];split.
  - cbn [nested_outer_frame iteration_resume loop_next_index loop_step];ring.
  - split;[cbn [nested_inner_frame loop_next_index loop_step];ring|];auto.
Qed.

Definition nested_outer_cache iw ids control := match control with
  | ThreadRunning _ _ _ _ (ResumeLoop outer FinishThread)
  | ThreadRunning _ _ _ _ (ResumeLoop _ (ResumeLoop outer FinishThread))=>
      nested_cached_row_bound iw ids (resume_environment (loop_parent outer)) (loop_upper outer)
  | _=>True end.
Theorem nested_index_outer_cache : forall iw context ids prefix initial setup body control,
  nested_index_owned iw context ids prefix initial setup body control -> nested_outer_cache iw ids control.
Proof.
  intros iw context ids prefix initial setup body control H;destruct H;
    cbn [nested_outer_cache nested_outer_frame iteration_resume loop_parent loop_upper resume_environment];try exact I;assumption.
Qed.


Theorem nested_active_row_affine_facts : forall iw cfg context ids prefix initial setup body instruction following local outer memory event,
  nested_index_owned iw context ids prefix initial setup body
    (ThreadRunning YieldExit [] (RegionDo instruction following) local (ResumeLoop outer FinishThread)) ->
  thread_access iw cfg context
    (ThreadRunning YieldExit [] (RegionDo instruction following) local (ResumeLoop outer FinishThread)) memory=Returned (Some event) ->
  exists done remaining row,setup=done++instruction::remaining /\
    row=loop_next_index outer-loop_step outer /\
    affine_environment_models iw row 0 (affine_prefix_facts (nested_row_seed ids prefix) done) local.
Proof.
  intros iw cfg context ids prefix initial setup body instruction following local outer memory event Howned Eevent.
  remember (ThreadRunning YieldExit [] (RegionDo instruction following) local (ResumeLoop outer FinishThread)) as control eqn:Ec in Howned.
  destruct Howned as [done remaining env Ep Eenv|
    done remaining parent actual row high row_stride Esetup Hparent Houtercached Hlocal|
    done remaining parent row_parent actual row high row_stride column column_high column_stride Ebody Hparent Houtercached Hrow Hcached Hlocal|
    parent actual row high row_stride Hparent Houtercached|env|];try (inversion Ec).
  destruct remaining as [|head tail].
  - unfold nested_row_region,nested_inner_region in Ec;cbn [fold_right] in Ec;inversion Ec;subst.
    cbn [thread_access] in Eevent;discriminate.
  - unfold nested_row_region in Ec;cbn [fold_right] in Ec;inversion Ec;subst.
    exists done,tail,row;split;[reflexivity|];split;
      [cbn [nested_outer_frame iteration_resume loop_next_index loop_step];ring|exact Hlocal].
Qed.
