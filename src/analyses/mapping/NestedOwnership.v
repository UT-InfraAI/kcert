(** * Operational ownership for a two-level mapped loop.
    The invariant records the bindings in the running environment and in both
    saved loop frames. The primitive body remains independent of the kernel. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence AccessEvents Trace.
From Kcert.Analyses Require Import memory.RankOneAccess execution.IterationFootprints execution.IterationControl prefix.PurePrefix.
Import ListNotations.
Open Scope Z_scope.

Record nested_loop_ids := {
  nested_row_lower:nat; nested_row_upper:nat; nested_row_step:nat; nested_row_induction:nat;
  nested_column_lower:nat; nested_column_upper:nat; nested_column_step:nat; nested_column_induction:nat;
}.
Definition nested_leaf_instructionb instruction := match instruction with
  | ScalarInstruction _ _ _ | FloatingInstruction _ _ _
  | LoadInstruction _ _ _ | StoreInstruction _ _ _=>true
  | _=>false end.
Fixpoint nested_leaf_regionb region := match region with
  | RegionEnd YieldExit []=>true
  | RegionDo instruction following=>nested_leaf_instructionb instruction && nested_leaf_regionb following
  | _=>false end.
Lemma nested_leaf_primitive : forall instruction,
  nested_leaf_instructionb instruction=true -> primitive_instruction instruction=true.
Proof. destruct instruction;cbn;intros;try discriminate;reflexivity. Qed.
Lemma nested_leaf_preserves_existing : forall instruction iw cfg context fuel run env memory local final,
  nested_leaf_instructionb instruction=true ->
  eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,final) ->
  existing_bindings_preserved env local.
Proof.
  intros instruction iw cfg context fuel run env memory local final Hleaf E.
  destruct instruction;cbn in Hleaf;try discriminate;
    unfold eval_instruction_in_context in E;
    destruct (check_execution_context _ _) as [[]|r| |r|r];cbn [bind_execution] in E;try discriminate.
  all:repeat match type of E with
    | context[bind_execution ?outcome ?callback]=>let payload:=fresh "payload" in let reason:=fresh "reason" in
      let equation:=fresh "Eoperation" in destruct outcome as [payload|reason| |reason|reason] eqn:equation;
      cbn [bind_execution] in E;try discriminate
    end.
  all:inversion E;subst.
  all:try (intros id held H;exact H).
  all:eapply bind_fresh_preserves_existing;eassumption.
Qed.
Lemma nested_leaf_suffix : forall suffix body,
  iteration_suffix suffix body -> nested_leaf_regionb body=true -> nested_leaf_regionb suffix=true.
Proof.
  intros suffix body H;induction H;intros E;[exact E|].
  cbn in E;apply Bool.andb_true_iff in E as [_ E];apply IHiteration_suffix;exact E.
Qed.
Lemma nested_leaf_end : forall kind ids,
  nested_leaf_regionb (RegionEnd kind ids)=true -> kind=YieldExit /\ ids=[].
Proof. destruct kind;destruct ids;cbn;intros;try discriminate;auto. Qed.

Definition nested_inner_region ids body :=
  RegionDo (ForInstruction (nested_column_lower ids) (nested_column_upper ids) (nested_column_step ids)
    (nested_column_induction ids) [] [] [] [] body) (RegionEnd YieldExit []).
Definition nested_row_region ids setup body := fold_right RegionDo (nested_inner_region ids body) setup.
Definition nested_top_region ids prefix setup body :=
  fold_right RegionDo
    (iteration_loop_region (nested_row_lower ids) (nested_row_upper ids) (nested_row_step ids)
      (nested_row_induction ids) (nested_row_region ids setup body)) prefix.
Definition nested_outer_frame ids setup body parent row high row_stride :=
  iteration_resume parent (nested_row_induction ids) (nested_row_region ids setup body) row high row_stride.
Definition nested_inner_parent env :=
  {|resume_exit:=YieldExit;resume_types:=[];resume_results:=[];
    resume_region:=RegionEnd YieldExit [];resume_environment:=env|}.
Definition nested_inner_frame ids body parent column high column_stride :=
  {|loop_parent:=nested_inner_parent parent;loop_induction:=nested_column_induction ids;
    loop_arguments:=[];loop_types:=[];loop_region:=body;loop_next_index:=column+column_stride;
    loop_upper:=high;loop_step:=column_stride|}.
Definition nested_mapping_environment ids row_owner row_stride column_owner column_stride (env:runtime_environment) :=
  env (nested_row_lower ids)=Some (ScalarBinding (Bits Index row_owner)) /\
  env (nested_row_step ids)=Some (ScalarBinding (Bits Index row_stride)) /\
  env (nested_column_lower ids)=Some (ScalarBinding (Bits Index column_owner)) /\
  env (nested_column_step ids)=Some (ScalarBinding (Bits Index column_stride)).
Lemma nested_mapping_preserved : forall ids ro rs co cs env local,
  existing_bindings_preserved env local -> nested_mapping_environment ids ro rs co cs env ->
  nested_mapping_environment ids ro rs co cs local.
Proof. intros ids ro rs co cs env local H [Ha [Hb [Hc Hd]]];repeat split;eapply H;eassumption. Qed.
Definition nested_row_environment parameters values ids ro rs co cs row env :=
  parameter_environment parameters values env /\ nested_mapping_environment ids ro rs co cs env /\
  env (nested_row_induction ids)=Some (ScalarBinding (Bits Index row)).
Definition nested_element_environment parameters values ids ro rs co cs row column env :=
  nested_row_environment parameters values ids ro rs co cs row env /\
  env (nested_column_induction ids)=Some (ScalarBinding (Bits Index column)).
Lemma nested_row_preserved : forall parameters values ids ro rs co cs row env local,
  existing_bindings_preserved env local -> nested_row_environment parameters values ids ro rs co cs row env ->
  nested_row_environment parameters values ids ro rs co cs row local.
Proof.
  intros parameters values ids ro rs co cs row env local H [Hp [Hm Hr]];split.
  - eapply parameter_environment_preserved;eassumption.
  - split;[eapply nested_mapping_preserved;eassumption|eapply H;exact Hr].
Qed.
Lemma nested_element_preserved : forall parameters values ids ro rs co cs row column env local,
  existing_bindings_preserved env local -> nested_element_environment parameters values ids ro rs co cs row column env ->
  nested_element_environment parameters values ids ro rs co cs row column local.
Proof. intros parameters values ids ro rs co cs row column env local H [Hr Hc];split;
  [eapply nested_row_preserved;eassumption|eapply H;exact Hc]. Qed.

Inductive nested_control_owned iw context parameters values ids prefix initial setup body ro rs co cs : thread_control->Prop :=
  | NestedOwnedPrefix : forall done remaining env,
      prefix=done++remaining -> eval_pure_prefix iw context done initial=Returned env ->
      nested_control_owned iw context parameters values ids prefix initial setup body ro rs co cs
        (ThreadRunning ReturnExit [] (nested_top_region ids remaining setup body) env FinishThread)
  | NestedOwnedRow : forall remaining parent local row_round high,
      (exists done,setup=done++remaining) -> 0<=row_round -> ro+row_round*rs<high ->
      parameter_environment parameters values parent -> nested_mapping_environment ids ro rs co cs parent ->
      nested_row_environment parameters values ids ro rs co cs (ro+row_round*rs) local ->
      nested_control_owned iw context parameters values ids prefix initial setup body ro rs co cs
        (ThreadRunning YieldExit [] (nested_row_region ids remaining body) local
          (ResumeLoop (nested_outer_frame ids setup body parent (ro+row_round*rs) high rs) FinishThread))
  | NestedOwnedElement : forall parent row_parent suffix local row_round high column_round column_high,
      0<=row_round -> 0<=column_round -> ro+row_round*rs<high -> co+column_round*cs<column_high -> parameter_environment parameters values parent ->
      nested_mapping_environment ids ro rs co cs parent -> iteration_suffix suffix body ->
      nested_row_environment parameters values ids ro rs co cs (ro+row_round*rs) row_parent ->
      nested_element_environment parameters values ids ro rs co cs (ro+row_round*rs) (co+column_round*cs) local ->
      nested_control_owned iw context parameters values ids prefix initial setup body ro rs co cs
        (ThreadRunning YieldExit [] suffix local
          (ResumeLoop (nested_inner_frame ids body row_parent (co+column_round*cs) column_high cs)
            (ResumeLoop (nested_outer_frame ids setup body parent (ro+row_round*rs) high rs) FinishThread)))
  | NestedOwnedRowYield : forall parent local row_round high,
      0<=row_round -> ro+row_round*rs<high -> parameter_environment parameters values parent -> nested_mapping_environment ids ro rs co cs parent ->
      nested_row_environment parameters values ids ro rs co cs (ro+row_round*rs) local ->
      nested_control_owned iw context parameters values ids prefix initial setup body ro rs co cs
        (ThreadRunning YieldExit [] (RegionEnd YieldExit []) local
          (ResumeLoop (nested_outer_frame ids setup body parent (ro+row_round*rs) high rs) FinishThread))
  | NestedOwnedReturn : forall env,
      nested_control_owned iw context parameters values ids prefix initial setup body ro rs co cs
        (ThreadRunning ReturnExit [] (RegionEnd ReturnExit []) env FinishThread)
  | NestedOwnedFinished :
      nested_control_owned iw context parameters values ids prefix initial setup body ro rs co cs ThreadFinished.

Lemma nested_enter_outer_owned : forall iw context parameters values ids prefix initial setup body ro rs co cs
    parent row_round high active,
  0<=ro -> 0<rs -> 0<=row_round -> parameter_environment parameters values parent ->
  nested_mapping_environment ids ro rs co cs parent ->
  enter_loop iw (iteration_parent parent) (nested_row_induction ids) [] [] (nested_row_region ids setup body)
    (ro+row_round*rs) high rs [] FinishThread=Returned active ->
  nested_control_owned iw context parameters values ids prefix initial setup body ro rs co cs active.
Proof.
  intros iw context parameters values ids prefix initial setup body ro rs co cs parent row_round high active Ho Hs Hr Hp Hm E.
  unfold enter_loop in E;cbn [runtime_arguments_check] in E.
  destruct (ro+row_round*rs <? high) eqn:Eactive.
  - apply Z.ltb_lt in Eactive.
    destruct (signed_index_rangeb iw (ro+row_round*rs+rs)) eqn:Eupdate;[|discriminate].
    apply signed_index_rangeb_spec in Eupdate;unfold signed_index_range in Eupdate.
    assert (Hvalid:value_well_formed iw (Bits Index (ro+row_round*rs))).
    { unfold value_well_formed;pose proof (index_half_modulus iw);nia. }
    cbn [iteration_parent resume_environment bind_runtime_values] in E.
    unfold make_bits in E;rewrite (normalize_bits_small _ _ _ Hvalid) in E.
    destruct (bind_fresh parent (nested_row_induction ids) (ScalarBinding (Bits Index (ro+row_round*rs))))
      as [local|r| |r|r] eqn:Ebind;cbn [bind_execution bind_runtime_values] in E;try discriminate.
    inversion E;subst active;eapply NestedOwnedRow.
    + exists [];reflexivity.
    + exact Hr.
    + exact Eactive.
    + exact Hp.
    + exact Hm.
    + split;[eapply parameter_environment_preserved;[eapply bind_fresh_preserves_existing;exact Ebind|exact Hp]|].
      split;[eapply nested_mapping_preserved;[eapply bind_fresh_preserves_existing;exact Ebind|exact Hm]|].
      eapply bind_fresh_lookup;exact Ebind.
  - unfold resume_parent in E;cbn [iteration_parent bind_runtime_values resume_environment resume_results
      resume_exit resume_types resume_region bind_execution] in E.
    inversion E;subst;constructor.
Qed.
Lemma nested_enter_inner_owned : forall iw context parameters values ids prefix initial setup body ro rs co cs
    parent row_parent row_round high column_round column_high active,
  0<=co -> 0<cs -> 0<=row_round -> 0<=column_round -> ro+row_round*rs<high -> parameter_environment parameters values parent ->
  nested_mapping_environment ids ro rs co cs parent ->
  nested_row_environment parameters values ids ro rs co cs (ro+row_round*rs) row_parent ->
  enter_loop iw (nested_inner_parent row_parent) (nested_column_induction ids) [] [] body
    (co+column_round*cs) column_high cs []
    (ResumeLoop (nested_outer_frame ids setup body parent (ro+row_round*rs) high rs) FinishThread)=Returned active ->
  nested_control_owned iw context parameters values ids prefix initial setup body ro rs co cs active.
Proof.
  intros iw context parameters values ids prefix initial setup body ro rs co cs parent row_parent row_round high column_round column_high active
    Ho Hs Hr Hc Hrbound Hp Hm Hrow E.
  unfold enter_loop in E;cbn [runtime_arguments_check] in E.
  destruct (co+column_round*cs <? column_high) eqn:Eactive.
  - apply Z.ltb_lt in Eactive.
    destruct (signed_index_rangeb iw (co+column_round*cs+cs)) eqn:Eupdate;[|discriminate].
    apply signed_index_rangeb_spec in Eupdate;unfold signed_index_range in Eupdate.
    assert (Hvalid:value_well_formed iw (Bits Index (co+column_round*cs))).
    { unfold value_well_formed;pose proof (index_half_modulus iw);nia. }
    cbn [nested_inner_parent resume_environment bind_runtime_values] in E.
    unfold make_bits in E;rewrite (normalize_bits_small _ _ _ Hvalid) in E.
    destruct (bind_fresh row_parent (nested_column_induction ids) (ScalarBinding (Bits Index (co+column_round*cs))))
      as [local|r| |r|r] eqn:Ebind;cbn [bind_execution bind_runtime_values] in E;try discriminate.
    inversion E;subst active;eapply NestedOwnedElement;try eassumption;[constructor|].
    split;[eapply nested_row_preserved;[eapply bind_fresh_preserves_existing;exact Ebind|exact Hrow]|].
    eapply bind_fresh_lookup;exact Ebind.
  - unfold resume_parent in E;cbn [nested_inner_parent bind_runtime_values resume_environment resume_results
      resume_exit resume_types resume_region bind_execution] in E.
    inversion E;subst;eapply NestedOwnedRowYield;eassumption.
Qed.

Theorem nested_control_step_preserves_bounded_owners : forall iw cfg context parameters values ids prefix initial setup body ro rs co cs
    control memory active final,
  check_execution_context iw context=Returned tt -> forallb pure_prefix_instruction prefix=true ->
  forallb nested_leaf_instructionb setup=true -> nested_leaf_regionb body=true ->
  parameter_environment parameters values initial -> 0<=ro<scalar_half iw Index -> 0<rs<scalar_half iw Index ->
  0<=co<scalar_half iw Index -> 0<cs<scalar_half iw Index ->
  (forall env,eval_pure_prefix iw context prefix initial=Returned env -> nested_mapping_environment ids ro rs co cs env) ->
  nested_control_owned iw context parameters values ids prefix initial setup body ro rs co cs control ->
  step_thread iw cfg context control memory=Returned (active,final) ->
  nested_control_owned iw context parameters values ids prefix initial setup body ro rs co cs active.
Proof.
  intros iw cfg context parameters values ids prefix initial setup body ro rs co cs control memory active final
    Hcontext Hprefix Hsetup Hbody Hinitial Hro Hrs Hco Hcs Hmapping Howned E.
  destruct Howned as [done remaining env Ep Eenv|
    remaining parent local rr high [done Esetup] Hrr Hrbound Hp Hm Hrow|
    parent row_parent suffix local rr high cr column_high Hrr Hcr Hrbound Hcbound Hp Hm Hsuffix Hrow Hlocal|
    parent local rr high Hrr Hrbound Hp Hm Hrow|env|].
  - destruct remaining as [|instruction rest].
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
  - destruct remaining as [|instruction rest].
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
  - pose proof (nested_leaf_suffix _ _ Hsuffix Hbody) as Hleafsuffix.
    destruct suffix as [kind names|instruction following].
    + destruct (nested_leaf_end _ _ Hleafsuffix) as [-> ->].
      unfold step_thread in E;rewrite Hcontext in E;cbn [exit_eqb lookup_bindings runtime_arguments_check
        resume_continuation nested_inner_frame loop_parent loop_induction loop_arguments loop_types loop_region loop_next_index
        loop_upper loop_step bind_execution] in E.
      destruct (enter_loop iw _ _ _ _ _ _ _ _ _ _) as [next|r| |r|r] eqn:Eenter;
        cbn [bind_execution] in E;try discriminate;inversion E;subst active.
      replace (co+cr*cs+cs) with (co+(cr+1)*cs) in Eenter by ring.
      eapply (nested_enter_inner_owned iw context parameters values ids prefix initial setup body ro rs co cs parent row_parent rr high (cr+1) column_high);
        [lia|lia|exact Hrr|lia|exact Hrbound|exact Hp|exact Hm|exact Hrow|exact Eenter].
    + cbn in Hleafsuffix;apply Bool.andb_true_iff in Hleafsuffix as [Hleaf Hfollowing].
      rewrite (step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner (nested_leaf_primitive _ Hleaf) Hcontext) in E.
      destruct (eval_instruction_in_context iw cfg context 0 no_nested_runner instruction local memory)
        as [[after next_memory]|r| |r|r] eqn:Estep;cbn [bind_execution] in E;try discriminate;inversion E;subst active final.
      eapply NestedOwnedElement;try eassumption.
      * eapply iteration_suffix_next;exact Hsuffix.
      * eapply nested_element_preserved;[eapply nested_leaf_preserves_existing;[exact Hleaf|exact Estep]|exact Hlocal].
  - unfold step_thread in E;rewrite Hcontext in E;cbn [exit_eqb lookup_bindings runtime_arguments_check
      resume_continuation nested_outer_frame iteration_resume loop_parent loop_induction loop_arguments loop_types loop_region loop_next_index
      loop_upper loop_step bind_execution] in E.
    destruct (enter_loop iw _ _ _ _ _ _ _ _ _ _) as [next|r| |r|r] eqn:Eenter;
      cbn [bind_execution] in E;try discriminate;inversion E;subst active.
    replace (ro+rr*rs+rs) with (ro+(rr+1)*rs) in Eenter by ring.
    eapply (nested_enter_outer_owned iw context parameters values ids prefix initial setup body ro rs co cs parent (rr+1) high);
      [lia|lia|lia|exact Hp|exact Hm|exact Eenter].
  - unfold step_thread in E;rewrite Hcontext in E;cbn [exit_eqb lookup_bindings runtime_arguments_check resume_continuation bind_execution] in E.
    inversion E;subst;constructor.
  - unfold step_thread in E;rewrite Hcontext in E;discriminate.
Qed.

Theorem nested_control_step_preserves : forall iw cfg context parameters values ids prefix initial setup body ro rs co cs
    control memory active final,
  check_execution_context iw context=Returned tt -> forallb pure_prefix_instruction prefix=true ->
  forallb nested_leaf_instructionb setup=true -> nested_leaf_regionb body=true ->
  parameter_environment parameters values initial -> 0<=ro<rs -> 0<rs<scalar_half iw Index ->
  0<=co<cs -> 0<cs<scalar_half iw Index ->
  (forall env,eval_pure_prefix iw context prefix initial=Returned env -> nested_mapping_environment ids ro rs co cs env) ->
  nested_control_owned iw context parameters values ids prefix initial setup body ro rs co cs control ->
  step_thread iw cfg context control memory=Returned (active,final) ->
  nested_control_owned iw context parameters values ids prefix initial setup body ro rs co cs active.
Proof.
 intros iw cfg context parameters values ids prefix initial setup body ro rs co cs control memory active final
  Context Prefix Setup Body Initial Row RowStride Column ColumnStride Mapping Owned Execute.
 eapply nested_control_step_preserves_bounded_owners;try eassumption;lia.
Qed.

Definition nested_access_origin parameters values ids setup body ro rs co cs control :=
  (exists rr instruction remaining local continuation,
    0<=rr /\ In instruction setup /\ nested_row_environment parameters values ids ro rs co cs (ro+rr*rs) local /\
    control=ThreadRunning YieldExit [] (RegionDo instruction (nested_row_region ids remaining body)) local continuation) \/
  (exists rr cr instruction following local continuation,
    0<=rr /\ 0<=cr /\ iteration_instruction_in instruction body /\
    nested_element_environment parameters values ids ro rs co cs (ro+rr*rs) (co+cr*cs) local /\
    control=ThreadRunning YieldExit [] (RegionDo instruction following) local continuation).
Theorem nested_owned_access_origin : forall iw cfg context parameters values ids prefix initial setup body ro rs co cs control memory event,
  forallb pure_prefix_instruction prefix=true ->
  nested_control_owned iw context parameters values ids prefix initial setup body ro rs co cs control ->
  thread_access iw cfg context control memory=Returned (Some event) ->
  nested_access_origin parameters values ids setup body ro rs co cs control.
Proof.
  intros iw cfg context parameters values ids prefix initial setup body ro rs co cs control memory event Hprefix Howned E.
  destruct Howned as [done remaining env Ep Eenv|
    remaining parent local rr high [done Esetup] Hrr Hrbound Hp Hm Hrow|
    parent row_parent suffix local rr high cr column_high Hrr Hcr Hrbound Hcbound Hp Hm Hsuffix Hrow Hlocal|
    parent local rr high Hrr Hrbound Hp Hm Hrow|env|].
  - destruct remaining as [|instruction rest].
    + unfold nested_top_region,iteration_loop_region in E;cbn [fold_right thread_access] in E;discriminate.
    + assert (Hpure:pure_prefix_instruction instruction=true).
      { rewrite Ep,forallb_app in Hprefix;apply Bool.andb_true_iff in Hprefix as [_ Hr];cbn in Hr;
        apply Bool.andb_true_iff in Hr;exact (proj1 Hr). }
      unfold nested_top_region in E;cbn [fold_right thread_access] in E.
      destruct instruction;cbn in Hpure,E;try discriminate.
  - destruct remaining as [|instruction rest].
    + unfold nested_row_region in E;cbn [fold_right] in E;unfold nested_inner_region in E;cbn [thread_access] in E;discriminate.
    + left;exists rr,instruction,rest,local,
        (ResumeLoop (nested_outer_frame ids setup body parent (ro+rr*rs) high rs) FinishThread).
      split;[exact Hrr|];split;[rewrite Esetup;apply in_or_app;right;left;reflexivity|].
      split;[exact Hrow|reflexivity].
  - destruct suffix as [kind names|instruction following];[cbn [thread_access] in E;discriminate|].
    right;exists rr,cr,instruction,following,local,
      (ResumeLoop (nested_inner_frame ids body row_parent (co+cr*cs) column_high cs)
        (ResumeLoop (nested_outer_frame ids setup body parent (ro+rr*rs) high rs) FinishThread)).
    split;[exact Hrr|];split;[exact Hcr|];split;[eapply iteration_suffix_member;exact Hsuffix|].
    split;[exact Hlocal|reflexivity].
  - cbn [thread_access] in E;discriminate.
  - cbn [thread_access] in E;discriminate.
  - cbn [thread_access] in E;discriminate.
Qed.

Theorem nested_execution_preserves_ownership : forall iw cfg context parameters values ids prefix initial setup body ro rs co cs
    control memory active final,
  check_execution_context iw context=Returned tt -> forallb pure_prefix_instruction prefix=true ->
  forallb nested_leaf_instructionb setup=true -> nested_leaf_regionb body=true ->
  parameter_environment parameters values initial -> 0<=ro<rs -> 0<rs<scalar_half iw Index ->
  0<=co<cs -> 0<cs<scalar_half iw Index ->
  (forall env,eval_pure_prefix iw context prefix initial=Returned env -> nested_mapping_environment ids ro rs co cs env) ->
  nested_control_owned iw context parameters values ids prefix initial setup body ro rs co cs control ->
  thread_execution iw cfg context control memory active final ->
  nested_control_owned iw context parameters values ids prefix initial setup body ro rs co cs active.
Proof.
  intros iw cfg context parameters values ids prefix initial setup body ro rs co cs control memory active final
    Hcontext Hprefix Hsetup Hbody Hinitial Hro Hrs Hco Hcs Hmapping Howned Hrun.
  revert Howned;induction Hrun;intros Howned;[exact Howned|].
  apply IHHrun;eapply nested_control_step_preserves;eassumption.
Qed.
Theorem nested_reachable_access_origin : forall iw cfg context parameters values ids prefix initial setup body ro rs co cs
    memory control final event,
  check_execution_context iw context=Returned tt -> forallb pure_prefix_instruction prefix=true ->
  forallb nested_leaf_instructionb setup=true -> nested_leaf_regionb body=true ->
  parameter_environment parameters values initial -> 0<=ro<rs -> 0<rs<scalar_half iw Index ->
  0<=co<cs -> 0<cs<scalar_half iw Index ->
  (forall env,eval_pure_prefix iw context prefix initial=Returned env -> nested_mapping_environment ids ro rs co cs env) ->
  thread_execution iw cfg context (initial_thread_control (nested_top_region ids prefix setup body) initial) memory control final ->
  thread_access iw cfg context control final=Returned (Some event) ->
  nested_access_origin parameters values ids setup body ro rs co cs control.
Proof.
  intros iw cfg context parameters values ids prefix initial setup body ro rs co cs memory control final event
    Hcontext Hprefix Hsetup Hbody Hinitial Hro Hrs Hco Hcs Hmapping Hrun Haccess.
  eapply nested_owned_access_origin;[exact Hprefix| |exact Haccess].
  eapply nested_execution_preserves_ownership;try eassumption.
  unfold initial_thread_control;eapply (NestedOwnedPrefix _ _ _ _ _ _ _ _ _ _ _ _ _ [] prefix initial);reflexivity.
Qed.

Theorem nested_active_element_bindings : forall iw context parameters values ids prefix initial setup body ro rs co cs
    suffix local inner outer,
  0<=ro -> 0<rs -> 0<=co -> 0<cs ->
  nested_control_owned iw context parameters values ids prefix initial setup body ro rs co cs
    (ThreadRunning YieldExit [] suffix local (ResumeLoop inner (ResumeLoop outer FinishThread))) ->
  exists rr cr,0<=rr /\ 0<=cr /\
    0<=ro+rr*rs<loop_upper outer /\ 0<=co+cr*cs<loop_upper inner /\
    local (nested_row_induction ids)=Some (ScalarBinding (Bits Index (ro+rr*rs))) /\
    local (nested_column_induction ids)=Some (ScalarBinding (Bits Index (co+cr*cs))).
Proof.
  intros iw context parameters values ids prefix initial setup body ro rs co cs suffix local inner outer Hro Hrs Hco Hcs Howned.
  remember (ThreadRunning YieldExit [] suffix local (ResumeLoop inner (ResumeLoop outer FinishThread))) as control eqn:Ec in Howned.
  destruct Howned as [done remaining env Ep Eenv|
    remaining parent actual rr high Esetup Hrr Hrbound Hp Hm Hrow|
    parent row_parent remaining actual rr high cr column_high Hrr Hcr Hrbound Hcbound Hp Hm Hsuffix Hrow Hlocal|
    parent actual rr high Hrr Hrbound Hp Hm Hrow|env|];inversion Ec;subst.
  destruct Hlocal as [[Hparameters [Hmap Hrowindex]] Hcolumnindex].
  exists rr,cr;split;[exact Hrr|];split;[exact Hcr|];split.
  - cbn [nested_outer_frame iteration_resume loop_upper];split;[nia|exact Hrbound].
  - split.
    + cbn [nested_inner_frame loop_upper];split;[nia|exact Hcbound].
    + split;assumption.
Qed.

Theorem nested_active_owner_coordinates : forall iw context parameters values ids prefix initial setup body ro rs co cs
    suffix local inner outer,
  0<=ro -> 0<rs -> 0<=co -> 0<cs ->
  nested_control_owned iw context parameters values ids prefix initial setup body ro rs co cs
    (ThreadRunning YieldExit [] suffix local (ResumeLoop inner (ResumeLoop outer FinishThread))) ->
  exists rr cr,0<=rr /\ 0<=cr /\
    0<=ro+rr*rs<loop_upper outer /\ 0<=co+cr*cs<loop_upper inner /\
    ro+rr*rs=loop_next_index outer-loop_step outer /\
    co+cr*cs=loop_next_index inner-loop_step inner /\ parameter_environment parameters values local.
Proof.
  intros iw context parameters values ids prefix initial setup body ro rs co cs suffix local inner outer Hro Hrs Hco Hcs Howned.
  remember (ThreadRunning YieldExit [] suffix local (ResumeLoop inner (ResumeLoop outer FinishThread))) as control eqn:Ec in Howned.
  destruct Howned as [done remaining env Ep Eenv|
    remaining parent actual rr high Esetup Hrr Hrbound Hp Hm Hrow|
    parent row_parent remaining actual rr high cr column_high Hrr Hcr Hrbound Hcbound Hp Hm Hsuffix Hrow Hlocal|
    parent actual rr high Hrr Hrbound Hp Hm Hrow|env|];inversion Ec;subst.
  destruct Hlocal as [[Hparameters [Hmap Hrowindex]] Hcolumnindex].
  exists rr,cr;split;[exact Hrr|];split;[exact Hcr|];split.
  - cbn [nested_outer_frame iteration_resume loop_upper];split;[nia|exact Hrbound].
  - split.
    + cbn [nested_inner_frame loop_upper];split;[nia|exact Hcbound].
    + split;[cbn [nested_outer_frame iteration_resume loop_next_index loop_step];ring|];split.
      * cbn [nested_inner_frame loop_next_index loop_step];ring.
      * exact Hparameters.
Qed.

Definition nested_outer_parameter_frame parameters values control := match control with
  | ThreadRunning _ _ _ _ (ResumeLoop outer FinishThread)
  | ThreadRunning _ _ _ _ (ResumeLoop _ (ResumeLoop outer FinishThread))=>
      parameter_environment parameters values (resume_environment (loop_parent outer))
  | _=>True end.
Theorem nested_owned_outer_parameters : forall iw context parameters values ids prefix initial setup body ro rs co cs control,
  nested_control_owned iw context parameters values ids prefix initial setup body ro rs co cs control ->
  nested_outer_parameter_frame parameters values control.
Proof.
  intros iw context parameters values ids prefix initial setup body ro rs co cs control H;destruct H;
    cbn [nested_outer_parameter_frame nested_outer_frame iteration_resume loop_parent resume_environment];try exact I;assumption.
Qed.


Theorem nested_active_row_owner_coordinate : forall iw context parameters values ids prefix initial setup body ro rs co cs
    suffix local outer,
  0<=ro -> 0<rs ->
  nested_control_owned iw context parameters values ids prefix initial setup body ro rs co cs
    (ThreadRunning YieldExit [] suffix local (ResumeLoop outer FinishThread)) ->
  exists rr,0<=rr /\ 0<=ro+rr*rs<loop_upper outer /\
    ro+rr*rs=loop_next_index outer-loop_step outer /\ parameter_environment parameters values local.
Proof.
  intros iw context parameters values ids prefix initial setup body ro rs co cs suffix local outer Hro Hrs Howned.
  remember (ThreadRunning YieldExit [] suffix local (ResumeLoop outer FinishThread)) as control eqn:Ec in Howned.
  destruct Howned as [done remaining env Ep Eenv|
    remaining parent actual rr high Esetup Hrr Hrbound Hp Hm Hrow|
    parent row_parent remaining actual rr high cr column_high Hrr Hcr Hrbound Hcbound Hp Hm Hsuffix Hrow Hlocal|
    parent actual rr high Hrr Hrbound Hp Hm Hrow|env|];inversion Ec;subst.
  all:exists rr;split;[exact Hrr|];split;
    [cbn [nested_outer_frame iteration_resume loop_upper];split;[nia|exact Hrbound]|];split;
    [cbn [nested_outer_frame iteration_resume loop_next_index loop_step];ring|exact (proj1 Hrow)].
Qed.
