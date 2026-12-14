(** * Actual affine SSA indices in a one-level grid-stride loop.
    Each body state retains its executed source prefix and cached row bound.
    The invariant applies under arbitrary shared-memory interleavings. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import memory.RankOneAccess prefix.PurePrefix execution.IterationControl mapping.NestedOwnership memory.IndexProvenance mapping.NestedIndexOwnership.
Import ListNotations.
Open Scope Z_scope.
Definition grouped_row_seed induction prefix := (induction,affine_row_index)::affine_prefix_facts [] prefix.
Definition grouped_prefix_models iw prefix env := forall row,
  affine_environment_models iw row 0 (affine_prefix_facts [] prefix) env.
Definition grouped_cached_bound iw upper (env:runtime_environment) high := exists ty raw,
  env upper=Some (ScalarBinding (Bits ty raw)) /\ high=signed_bits iw Index raw.
Inductive grouped_index_owned iw context prefix initial lower upper step induction body stride : thread_control->Prop :=
  | GroupedIndexPrefix : forall done remaining env,
      prefix=done++remaining -> eval_pure_prefix iw context done initial=Returned env ->
      grouped_index_owned iw context prefix initial lower upper step induction body stride
        (ThreadRunning ReturnExit [] (iteration_prefix_region remaining lower upper step induction body) env FinishThread)
  | GroupedIndexBody : forall done suffix parent local row high,
      body=fold_right RegionDo suffix done -> grouped_prefix_models iw prefix parent ->
      grouped_cached_bound iw upper parent high -> 0<=row<high ->
      affine_environment_models iw row 0 (affine_prefix_facts (grouped_row_seed induction prefix) done) local ->
      grouped_index_owned iw context prefix initial lower upper step induction body stride
        (ThreadRunning YieldExit [] suffix local
          (ResumeLoop (iteration_resume parent induction body row high stride) FinishThread))
  | GroupedIndexReturn : forall env,
      grouped_index_owned iw context prefix initial lower upper step induction body stride
        (ThreadRunning ReturnExit [] (RegionEnd ReturnExit []) env FinishThread)
  | GroupedIndexFinished : grouped_index_owned iw context prefix initial lower upper step induction body stride ThreadFinished.
Lemma grouped_enter_index_owned : forall iw context prefix initial lower upper step induction body stride parent row high active,
  grouped_prefix_models iw prefix parent -> grouped_cached_bound iw upper parent high -> 0<=row ->
  enter_loop iw (iteration_parent parent) induction [] [] body row high stride [] FinishThread=Returned active ->
  grouped_index_owned iw context prefix initial lower upper step induction body stride active.
Proof.
  intros iw context prefix initial lower upper step induction body stride parent row high active Hp Hcache Hr E.
  unfold enter_loop in E;cbn [runtime_arguments_check] in E.
  destruct (row<?high) eqn:Hactive.
  - apply Z.ltb_lt in Hactive;destruct (signed_index_rangeb iw (row+stride));[|discriminate].
    cbn [iteration_parent resume_environment bind_runtime_values] in E.
    destruct (bind_fresh parent induction (ScalarBinding (make_bits iw Index row))) as [local|r| |r|r] eqn:Eb;
      cbn [bind_execution bind_runtime_values] in E;try discriminate.
    inversion E;subst active;eapply (GroupedIndexBody _ _ _ _ _ _ _ _ _ _ [] body parent local row high).
    + reflexivity.
    + exact Hp.
    + exact Hcache.
    + lia.
    + cbn [affine_prefix_facts];unfold grouped_row_seed.
      eapply affine_bind_seed_sound;[apply Hp|rewrite affine_value_row;exact Eb].
  - cbn [resume_continuation iteration_parent resume_exit resume_types resume_results resume_region
      resume_environment bind_runtime_values bind_execution] in E;inversion E;subst;constructor.
Qed.
Theorem grouped_index_step_preserves : forall iw cfg context prefix initial lower upper step induction body owner stride control memory active final,
  check_execution_context iw context=Returned tt -> forallb pure_prefix_instruction prefix=true -> nested_leaf_regionb body=true ->
  0<=owner<stride -> 0<stride<scalar_half iw Index ->
  (forall env,eval_pure_prefix iw context prefix initial=Returned env ->
    env lower=Some (ScalarBinding (Bits Index owner)) /\ env step=Some (ScalarBinding (Bits Index stride))) ->
  grouped_index_owned iw context prefix initial lower upper step induction body stride control ->
  step_thread iw cfg context control memory=Returned (active,final) ->
  grouped_index_owned iw context prefix initial lower upper step induction body stride active.
Proof.
  intros iw cfg context prefix initial lower upper step induction body owner stride control memory active final
    Hcontext Hprefix Hbody Howner Hstride Hmapping Howned E.
  destruct Howned as [done remaining env Ep Eenv|done suffix parent local row high Ebody Hparent Hcache Hrow Hlocal|env|].
  - destruct remaining as [|instruction rest].
    + assert (Efull:eval_pure_prefix iw context prefix initial=Returned env) by (rewrite Ep,app_nil_r;exact Eenv).
      destruct (Hmapping env Efull) as [Elower Estep].
      unfold iteration_prefix_region,iteration_loop_region in E;cbn [fold_right] in E.
      unfold step_thread in E;rewrite Hcontext in E;cbn [bind_execution] in E.
      assert (Elo:lookup_scalar env lower=Returned (Bits Index owner)) by (unfold lookup_scalar;rewrite Elower;reflexivity).
      rewrite Elo in E;cbn [bind_execution] in E.
      destruct (lookup_scalar env upper) as [high|r| |r|r] eqn:Eupper;cbn [bind_execution] in E;try discriminate.
      assert (Edelta:lookup_scalar env step=Returned (Bits Index stride)) by (unfold lookup_scalar;rewrite Estep;reflexivity).
      rewrite Edelta in E;cbn [lookup_bindings bind_execution] in E.
      unfold begin_loop in E;cbn [length resume_results Nat.eqb andb runtime_arguments_check] in E.
      destruct (scalar_arguments_check iw [Index;Index;Index] [Bits Index owner;high;Bits Index stride]);
        cbn [andb bind_execution] in E;[|discriminate].
      destruct high as [ty raw|ty];cbn [bind_execution] in E;[|discriminate].
      rewrite (signed_nonnegative_index iw owner ltac:(lia)),(signed_nonnegative_index iw stride ltac:(lia)) in E.
      rewrite (proj2 (Z.ltb_lt _ _) (proj1 Hstride)) in E.
      destruct (enter_loop iw _ _ _ _ _ _ _ _ _ _) as [next|r| |r|r] eqn:Eenter;
        cbn [bind_execution] in E;try discriminate;inversion E;subst active.
      eapply (grouped_enter_index_owned iw context prefix initial lower upper step induction body stride env owner (signed_bits iw Index raw));[| |lia|exact Eenter].
      * intros rr;eapply (affine_pure_prefix_facts_sound prefix iw cfg);[apply Forall_forall;apply forallb_forall;exact Hprefix|exact Efull|].
        intros id expression Hin;contradiction.
      * exists ty,raw;split;[|reflexivity].
        unfold lookup_scalar in Eupper;destruct (env upper) as [binding|] eqn:Ebinding;[|discriminate].
        destruct binding;try discriminate;inversion Eupper;subst;reflexivity.
    + assert (Hpure:pure_prefix_instruction instruction=true).
      { rewrite Ep,forallb_app in Hprefix;apply Bool.andb_true_iff in Hprefix as [_ Hr];cbn in Hr;
        apply Bool.andb_true_iff in Hr;exact (proj1 Hr). }
      assert (Hprimitive:primitive_instruction instruction=true) by (destruct instruction;cbn in Hpure;try discriminate;reflexivity).
      unfold iteration_prefix_region in E;cbn [fold_right] in E.
      rewrite (step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner Hprimitive Hcontext),
        (pure_instruction_memory_independent _ _ _ _ _ _ _ _ Hpure) in E.
      destruct (eval_pure_instruction iw context instruction env) as [local|r| |r|r] eqn:Einstruction;
        cbn [bind_execution] in E;try discriminate;inversion E;subst active final.
      eapply (GroupedIndexPrefix _ _ _ _ _ _ _ _ _ _ (done++[instruction]) rest local).
      * rewrite Ep,<-app_assoc;reflexivity.
      * rewrite pure_prefix_append,Eenv;cbn [bind_execution eval_pure_prefix];rewrite Einstruction;reflexivity.
  - assert (Hsuffix:nested_leaf_regionb suffix=true) by (eapply nested_leaf_fold_suffix;rewrite <-Ebody;exact Hbody).
    destruct suffix as [kind ids|instruction following].
    + destruct (nested_leaf_end _ _ Hsuffix) as [-> ->].
      unfold step_thread in E;rewrite Hcontext in E;cbn [exit_eqb lookup_bindings runtime_arguments_check
        resume_continuation iteration_resume loop_parent loop_induction loop_arguments loop_types loop_region loop_next_index
        loop_upper loop_step bind_execution] in E.
      destruct (enter_loop iw _ _ _ _ _ _ _ _ _ _) as [next|r| |r|r] eqn:Eenter;
        cbn [bind_execution] in E;try discriminate;inversion E;subst active.
      eapply (grouped_enter_index_owned iw context prefix initial lower upper step induction body stride parent (row+stride) high);[exact Hparent|exact Hcache|lia|exact Eenter].
    + cbn in Hsuffix;apply Bool.andb_true_iff in Hsuffix as [Hleaf Hfollowing].
      rewrite (step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner (nested_leaf_primitive _ Hleaf) Hcontext) in E.
      destruct (eval_instruction_in_context iw cfg context 0 no_nested_runner instruction local memory)
        as [[after next_memory]|r| |r|r] eqn:Estep;cbn [bind_execution] in E;try discriminate;inversion E;subst active final.
      eapply (GroupedIndexBody _ _ _ _ _ _ _ _ _ _ (done++[instruction]) following parent after row high).
      * rewrite fold_right_app;cbn;exact Ebody.
      * exact Hparent.
      * exact Hcache.
      * exact Hrow.
      * rewrite affine_prefix_facts_append;cbn [affine_prefix_facts].
        eapply affine_instruction_facts_sound;[unfold affine_primitiveb;rewrite Hleaf;reflexivity|exact Hlocal|exact Estep].
  - unfold step_thread in E;rewrite Hcontext in E;cbn [exit_eqb lookup_bindings runtime_arguments_check resume_continuation bind_execution] in E;
      inversion E;subst;constructor.
  - unfold step_thread in E;rewrite Hcontext in E;discriminate.
Qed.
Theorem grouped_active_affine_facts : forall iw context prefix initial lower upper step induction body stride suffix local frame,
  grouped_index_owned iw context prefix initial lower upper step induction body stride
    (ThreadRunning YieldExit [] suffix local (ResumeLoop frame FinishThread)) ->
  exists done row,
    body=fold_right RegionDo suffix done /\ row=loop_next_index frame-stride /\ 0<=row<loop_upper frame /\
    grouped_cached_bound iw upper (resume_environment (loop_parent frame)) (loop_upper frame) /\
    affine_environment_models iw row 0 (affine_prefix_facts (grouped_row_seed induction prefix) done) local.
Proof.
  intros iw context prefix initial lower upper step induction body stride suffix local frame H.
  remember (ThreadRunning YieldExit [] suffix local (ResumeLoop frame FinishThread)) as control eqn:E in H.
  destruct H as [done remaining env Ep Eenv|done actual_suffix parent actual row high Ebody Hparent Hcache Hrow Hlocal|env|];
    inversion E;subst;try discriminate.
  exists done,row;split;[reflexivity|];split;[cbn [iteration_resume loop_next_index];ring|].
  cbn [iteration_resume loop_upper loop_parent iteration_parent resume_environment];auto.
Qed.
