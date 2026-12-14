(** * The whole serial kernel and its reassociated candidate.
    The root prefix is shared; the candidate's extra root constants bind only
    fresh identities. The outer and row loops have the same bounds in both
    programs and run their bodies in lock-step; every row is related by
    [row_step], and the observer collects one observation per row. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Analyses.numerics Require Import ReassociatedFmaChains.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingBits FloatingNumericalBudget ExecutionOutcome RuntimeBinding RuntimeTypes
  RuntimeMemory Structured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext.
From Kcert.Spec.problem Require Import FloatingObservation NumericalObservation.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.readonly Require Import ReadonlyRegion.
From Kcert.Analyses.execution Require Import IterationFootprints RuntimeResultReadFrames ScopedStructuredRenaming StructuredBindingFrame.
From Kcert.Analyses.samefusion Require Import SameIndexTransport.
From Kcert.Forms.reassociate_fma_carries Require Import Syntax Observer FoldSteps Chains ScopedPrefix MemoryTransport TreeSemantics
  CandidateSyntax LaneRun BindingBudget Provenance ObserverTransport ObserverLength ObserverFuel SimulationSupport RowSupport RowSimulation.
Import ListNotations.
Open Scope Z_scope.

(** Lock-step iterations of two void loops with the same bounds. *)
Lemma void_steps_lockstep : forall {A} (original candidate:Z->byte_memory->byte_memory->Prop)
    (relation:list A->byte_memory->byte_memory->Prop) (observe:Z->execution_outcome (list A)) upper step
    lower count_original count_candidate original_memory candidate_memory original_final candidate_final acc fuel,
  void_steps original upper step lower count_original original_memory original_final ->
  void_steps candidate upper step lower count_candidate candidate_memory candidate_final ->
  (count_original<=fuel)%nat ->
  relation acc original_memory candidate_memory ->
  (forall index acc original_memory candidate_memory original_next candidate_next,index<upper ->
     relation acc original_memory candidate_memory -> original index original_memory original_next ->
     candidate index candidate_memory candidate_next ->
     exists pieces,observe index=Returned pieces /\ relation (acc++pieces) original_next candidate_next) ->
  exists collected,fma_collect fuel observe lower upper step=Returned collected /\ relation (acc++collected) original_final candidate_final.
Proof.
  intros A original candidate relation observe upper step lower count_original count_candidate original_memory candidate_memory
    original_final candidate_final acc fuel Original.
  revert count_candidate candidate_memory candidate_final acc fuel.
  induction Original as [index memory Stop|index count memory middle final Active Step Steps IH];
    intros count_candidate candidate_memory candidate_final acc fuel Candidate Fuel Related Body.
  - inversion Candidate as [? ? Stop'|? ? ? ? ? Active' _ _];subst;[|lia].
    exists [];split;[destruct fuel;cbn [fma_collect];destruct (index<?upper) eqn:Less;
      solve [reflexivity|apply Z.ltb_lt in Less;lia]|rewrite app_nil_r;exact Related].
  - inversion Candidate as [? ? Stop'|? count' ? middle' ? Active' Step' Steps'];subst;[lia|].
    destruct fuel as [|fuel];[lia|].
    destruct (Body index acc memory candidate_memory middle middle' Active Related Step Step') as [pieces [Observed Next]].
    destruct (IH count' middle' candidate_final (acc++pieces) fuel Steps' ltac:(lia) Next Body) as [collected [Collected Final]].
    exists (pieces++collected);split.
    + cbn [fma_collect];destruct (index<?upper) eqn:Less;[|apply Z.ltb_ge in Less;lia].
      rewrite Observed;cbn [bind_execution];rewrite Collected;reflexivity.
    + rewrite app_assoc;exact Final.
Qed.

Lemma region_end_any : forall fuel iw cfg context kind env memory values final,
  eval_region_in_context fuel iw cfg context kind [] (RegionEnd kind []) env memory=Returned (values,final) -> final=memory.
Proof.
  intros fuel iw cfg context kind env memory values final Run;destruct fuel as [|fuel];cbn in Run;
    destruct (check_execution_context iw context) as [[]| | | |];cbn in Run;try discriminate.
  destruct (exit_eqb kind kind);cbn in Run;try discriminate;inversion Run;reflexivity.
Qed.

Section Kernel.
Variable iw:index_width.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Context:check_execution_context iw context=Returned tt.
Variable shape:fma_source_shape.
Variable candidate:fma_candidate_shape.
Variable base:nat.
Variable excluded:nat.
Variable views:list nat.
Variables block_support term_support original_inner bound all:list nat.
Hypothesis Block:fma_block_facts shape block_support.
Hypothesis Term:fma_term_facts shape term_support.
Hypothesis Static:forall prior j lane rest,candidate_lane_list candidate=prior++(j,lane)::rest ->
  lane_static shape candidate original_inner (tile_bound_at shape candidate prior) lane.
Variable tree:join_tree.
Hypothesis Tree:describe_join_tree (candidate_fulls candidate) (shape_fold_result shape) (candidate_tree candidate)=Some tree.
Hypothesis FullsDistinct:NoDup (candidate_fulls candidate).
Hypothesis SetupScoped:scoped_prefix (below base) (fun id=>id) (shape_row_setup shape) (shape_row_setup shape).
Hypothesis PostScoped:scoped_prefix (post_scope base shape) (fun id=>id) (shape_row_post shape) (shape_row_post shape).
Hypothesis BlockScoped:scoped_prefix (below base) (fun id=>id) (shape_block_prefix shape) (shape_block_prefix shape).
Hypothesis TermScoped:scoped_prefix (below base) (fun id=>id) (shape_term_prefix shape) (shape_term_prefix shape).
Hypothesis SetupChecked:forallb (transport_instructionb views) (shape_row_setup shape)=true.
Hypothesis PostChecked:forallb (transport_instructionb views) (shape_row_post shape)=true.
Hypothesis ObservedChecked:forallb (transport_instructionb views) (shape_block_prefix shape++shape_term_prefix shape)=true.
Hypothesis ViewsScoped:forall id,In id views -> post_scope base shape id.
Hypothesis ShapeIds:Forall (below base) (fma_shape_ids shape).
Hypothesis StoreIds:Forall (post_scope base shape) (shape_store_view shape::shape_store_indices shape).
Hypothesis PostKeeps:~In (shape_fold_result shape) (runtime_prefix_result_ids (shape_row_post shape)).
Hypothesis FreshResults:forall id,In id (candidate_fulls candidate++runtime_prefix_result_ids (candidate_tree candidate)) ->
  id=shape_fold_result shape \/ ~(id<base)%nat.
Hypothesis SetupAvoids:forall id,In id (runtime_prefix_result_ids (shape_row_setup shape)) ->
  ~In id original_inner /\ id<>loop_induction (shape_fold shape) /\ id<>shape_fold_carry shape /\
  forall prior j lane rest (Split:candidate_lane_list candidate=prior++(j,lane)::rest),
    ~In id (static_inner _ _ _ _ _ (Static prior j lane rest Split)).
(* static facts of the tile loop *)
Hypothesis TileBound:In (candidate_tile candidate) bound.
Hypothesis CarryBound:forall lane,In lane (candidate_lanes candidate) -> In (lane_carry lane) bound.
Hypothesis AllBound:forall id,In id all -> In id bound.
Hypothesis Results:forall id,In id (runtime_prefix_result_ids (flat_map (render_lane shape candidate) (candidate_lanes candidate))) -> In id all.
Hypothesis TileFree:~In (candidate_tile candidate) all.
Hypothesis CarryFree:forall lane,In lane (candidate_lanes candidate) -> ~In (lane_carry lane) all.
Hypothesis Distinct:NoDup (candidate_tile candidate::map lane_carry (candidate_lanes candidate)).
Hypothesis IndexCarry:loop_induction (shape_fold shape)<>shape_fold_carry shape.
Hypothesis OffsetsOut:forall j lane,In (j,lane) (candidate_lane_list candidate) -> ~In (lane_offset lane) bound.
Hypothesis WidthOut:~In (candidate_width candidate) bound.
Hypothesis ThirtyTwoOut:~In (candidate_thirty_two candidate) bound.
Hypothesis UpperOut:~In (loop_upper (shape_fold shape)) bound.

Hypothesis PrefixChecked:forallb (transport_instructionb views) (shape_prefix shape)=true.
Hypothesis ExtraReadonly:forallb readonly_primitiveb (candidate_extra candidate)=true.
Hypothesis ExtraFresh:forall id,In id (runtime_prefix_result_ids (candidate_extra candidate)) -> ~(id<base)%nat.
Hypothesis OuterSetupScoped:scoped_prefix (below base) (fun id=>id) (shape_outer_setup shape) (shape_outer_setup shape).
Hypothesis OuterSetupChecked:forallb (transport_instructionb views) (shape_outer_setup shape)=true.
Hypothesis HeaderIds:Forall (below base) [loop_lower (shape_outer shape);loop_upper (shape_outer shape);loop_step (shape_outer shape);
  loop_induction (shape_outer shape);loop_lower (shape_row shape);loop_upper (shape_row shape);loop_step (shape_row shape)].
Variable inner_ids:list nat.
Hypothesis InnerListed:forall prior j lane rest (Split:candidate_lane_list candidate=prior++(j,lane)::rest) id,
  In id (static_inner _ _ _ _ _ (Static prior j lane rest Split)) -> In id inner_ids.
Hypothesis OriginalInnerListed:forall id,In id original_inner -> In id inner_ids.
Hypothesis OriginalInnerDistinct:forall id,In id original_inner -> id<>loop_induction (shape_fold shape) /\ id<>shape_fold_carry shape.
Definition kernel_unbound:=loop_induction (shape_fold shape)::shape_fold_carry shape::inner_ids.
Hypothesis UnboundFresh:forall id,In id kernel_unbound ->
  id<>loop_induction (shape_outer shape) /\ id<>loop_induction (shape_row shape) /\
  ~In id (runtime_prefix_result_ids (shape_outer_setup shape)).
Let lanes:=Z.of_nat (length (candidate_lanes candidate)).
Record root_constants (env:runtime_environment) (blocks tiles subs:Z) := {
  root_lower:env (loop_lower (shape_fold shape))=Some (ScalarBinding (Bits Index 0));
  root_upper:env (loop_upper (shape_fold shape))=Some (ScalarBinding (Bits Index blocks));
  root_fold_step:env (loop_step (shape_fold shape))=Some (ScalarBinding (Bits Index 1));
  root_sub_lower:env (loop_lower (shape_sub shape))=Some (ScalarBinding (Bits Index 0));
  root_sub_upper:env (loop_upper (shape_sub shape))=Some (ScalarBinding (Bits Index subs));
  root_sub_step:env (loop_step (shape_sub shape))=Some (ScalarBinding (Bits Index 1));
  root_initial:env (shape_fold_initial shape)=Some (fp32_binding 0);
  root_tiles:env (candidate_tiles candidate)=Some (ScalarBinding (Bits Index tiles));
  root_width:env (candidate_width candidate)=Some (ScalarBinding (Bits Index (32*lanes)));
  root_thirty_two:env (candidate_thirty_two candidate)=Some (ScalarBinding (Bits Index 32));
  root_offsets:forall j lane,In (j,lane) (candidate_lane_list candidate) -> env (lane_offset lane)=Some (ScalarBinding (Bits Index (32*j)))
}.
Lemma row_constants_of : forall root env blocks tiles subs,
  root_constants root blocks tiles subs -> existing_bindings_preserved root env ->
  (forall id,In id kernel_unbound -> env id=None) ->
  row_constants shape candidate original_inner Static env blocks tiles subs.
Proof.
  intros root env blocks tiles subs [L U S SL SU SS I T W TT O] Keeps Unbound.
  constructor;try (apply Keeps;assumption).
  - intros j lane Inside;apply Keeps,O,Inside.
  - intros prior j lane rest Split id Member;apply Unbound;right;right;exact (InnerListed prior j lane rest Split id Member).
  - intros id Member;split;[apply Unbound;right;right;exact (OriginalInnerListed id Member)|exact (OriginalInnerDistinct id Member)].
  - apply Unbound;left;reflexivity.
  - apply Unbound;right;left;reflexivity.
Qed.
Lemma header_below : forall id,In id [loop_lower (shape_outer shape);loop_upper (shape_outer shape);loop_step (shape_outer shape);
  loop_induction (shape_outer shape);loop_lower (shape_row shape);loop_upper (shape_row shape);loop_step (shape_row shape)] -> (id<base)%nat.
Proof. intros id Inside;rewrite Forall_forall in HeaderIds;exact (HeaderIds id Inside). Qed.
Ltac header_id:=apply header_below;cbn;tauto.

Theorem outer_step : forall root_original root_candidate outer (original_fuel candidate_fuel ofuel cfuel:nat) initial observations
    original_memory candidate_memory original_values original_final candidate_values candidate_final original_start candidate_start
    out_view (blocks tiles subs:Z),
  (forall id,(id<base)%nat -> root_candidate id=root_original id) ->
  root_constants root_candidate blocks tiles subs -> row_ranges iw candidate blocks tiles subs ->
  (forall setup terms,
    existing_bindings_preserved root_original setup ->
    fma_observe_fold iw cfg context ofuel shape setup initial=Returned terms ->
    length terms=(Z.to_nat blocks*(Z.to_nat subs*length (shape_term_fmas shape)))%nat ->
    fma_terms_budget_ok terms) ->
  (forall id,In id kernel_unbound -> root_candidate id=None) ->
  views_avoid excluded views root_original ->
  root_original (shape_store_view shape)=Some (FloatingMemrefBinding Binary32 out_view) -> view_allocation out_view=excluded ->
  bind_runtime_values root_original [loop_induction (shape_outer shape)] [ScalarBinding (make_bits iw Index outer)]=Returned original_start ->
  bind_runtime_values root_candidate [loop_induction (shape_outer shape)] [ScalarBinding (make_bits iw Index outer)]=Returned candidate_start ->
  row_memory_relation excluded (config_byte_order cfg) initial observations original_memory candidate_memory ->
  (original_fuel<=ofuel)%nat -> (candidate_fuel<=cfuel)%nat -> (ofuel<=cfuel)%nat ->
  eval_region_in_context original_fuel iw cfg context YieldExit [] (render_fma_outer_body shape [render_fma_fold shape])
    original_start original_memory=Returned (original_values,original_final) ->
  eval_region_in_context candidate_fuel iw cfg context YieldExit []
    (render_fma_outer_body shape (render_candidate_tile shape candidate::candidate_tree candidate))
    candidate_start candidate_memory=Returned (candidate_values,candidate_final) ->
  exists pieces,fma_observe_outer iw cfg context ofuel shape root_original initial outer=Returned pieces /\
    row_memory_relation excluded (config_byte_order cfg) initial (observations++pieces) original_final candidate_final.
Proof.
  intros root_original root_candidate outer original_fuel candidate_fuel ofuel cfuel initial observations original_memory candidate_memory
    original_values original_final candidate_values candidate_final original_start candidate_start out_view blocks tiles subs
    RootAgree Constants Ranges TermsBudgetOk RootUnbound Avoid StoreView StoreAllocation OriginalBind CandidateBind Related OriginalFuel CandidateFuel CFuel
    OriginalRun CandidateRun.
  pose proof (row_step iw cfg context Context shape candidate base excluded views block_support term_support original_inner bound all
    Block Term Static tree Tree FullsDistinct SetupScoped PostScoped BlockScoped TermScoped SetupChecked PostChecked
    ObservedChecked ViewsScoped ShapeIds StoreIds PostKeeps FreshResults SetupAvoids TileBound CarryBound AllBound Results TileFree
    CarryFree Distinct IndexCarry OffsetsOut WidthOut ThirtyTwoOut UpperOut) as Row.
  assert (Views:forall id,In id views -> below base id) by (intros id Inside;exact (proj1 (ViewsScoped id Inside))).
  assert (StartAgree:forall id,below base id -> candidate_start id=original_start id).
  { eapply bind_one_agree;[exact RootAgree|exact CandidateBind|exact OriginalBind]. }
  destruct Related as [OriginalInitial [CandidateInitial [Slots Numerical]]].
  assert (CandidateMemory:memories_agree_except excluded candidate_memory original_memory).
  { eapply memories_agree_except_trans;[exact CandidateInitial|apply memories_agree_except_sym;exact OriginalInitial]. }
  assert (StartKeeps:existing_bindings_preserved root_original original_start) by (eapply bind_runtime_values_preserves_existing;exact OriginalBind).
  assert (StartAvoid:views_avoid excluded views original_start) by (eapply views_avoid_extend;[exact StartKeeps|exact Avoid]).
  unfold render_fma_outer_body,fma_region_of in OriginalRun,CandidateRun.
  apply region_prefix_returned in OriginalRun as [o2 [original_local [original_state [OriginalPrefix OriginalEnd]]]].
  apply region_end_returned in OriginalEnd as [_ ->].
  apply prefix_app_returned in OriginalPrefix as [o1 [So [Mo1 [OriginalSetup OriginalLoop]]]].
  apply region_prefix_returned in CandidateRun as [c2 [candidate_local [candidate_state [CandidatePrefix CandidateEnd]]]].
  apply region_end_returned in CandidateEnd as [_ ->].
  apply prefix_app_returned in CandidatePrefix as [c1 [Sc [Mc1 [CandidateSetup CandidateLoop]]]].
  pose proof (prefix_remaining_le _ _ _ _ _ _ _ _ _ _ OriginalSetup) as O1.
  pose proof (prefix_remaining_le _ _ _ _ _ _ _ _ _ _ CandidateSetup) as C1.
  destruct (paired_prefix iw cfg context (shape_outer_setup shape) (below base) excluded views candidate_fuel original_fuel ofuel
    candidate_start original_start candidate_memory original_memory initial _ _ _ _ _ _ Context OuterSetupScoped OuterSetupChecked
    StartAgree Views StartAvoid CandidateMemory OriginalInitial OriginalFuel CandidateSetup OriginalSetup)
    as [-> [-> [SetupAgree [setup_rest ObservedSetup]]]].
  assert (SoKeeps:existing_bindings_preserved root_original So).
  { eapply preserved_trans;[exact StartKeeps|eapply prefix_preserved;exact OriginalSetup]. }
  assert (ScKeeps:existing_bindings_preserved root_candidate Sc).
  { eapply preserved_trans;[eapply bind_runtime_values_preserves_existing;exact CandidateBind|eapply prefix_preserved;exact CandidateSetup]. }
  assert (ScUnbound:forall id,In id kernel_unbound -> Sc id=None).
  { intros id Member;destruct (UnboundFresh id Member) as [NotOuter [_ NotSetup]].
    rewrite (actual_prefix_outside_results _ _ _ _ _ _ _ _ _ _ CandidateSetup id NotSetup).
    rewrite (bind_values_outside _ _ _ _ CandidateBind id ltac:(intros [E|[]];congruence));exact (RootUnbound id Member). }
  apply single_prefix_run in OriginalLoop as [oloop [-> [-> OriginalLoopRun]]].
  apply single_prefix_run in CandidateLoop as [cloop [-> [-> CandidateLoopRun]]].
  apply void_loop_run in OriginalLoopRun as [-> [lower [upper [step [ocount [OriginalBounds [Positive [OCount OriginalSteps]]]]]]]].
  apply void_loop_run in CandidateLoopRun as [-> [lower' [upper' [step' [ccount [CandidateBounds [_ [_ CandidateSteps]]]]]]]].
  rewrite (loop_bounds_transport iw (below base) (shape_row shape) Sc So SetupAgree ltac:(header_id) ltac:(header_id) ltac:(header_id))
    in CandidateBounds.
  rewrite OriginalBounds in CandidateBounds;injection CandidateBounds as <- <- <-.
  destruct (void_steps_lockstep _ _ (row_memory_relation excluded (config_byte_order cfg) initial)
    (fma_observe_row iw cfg context ofuel shape So initial) upper step lower ocount ccount original_memory candidate_memory
    original_state candidate_state observations ofuel OriginalSteps CandidateSteps ltac:(lia)
    (conj OriginalInitial (conj CandidateInitial (conj Slots Numerical))))
    as [collected [Collected Final]].
  - intros index acc mo mc mo2 mc2 _ Relation [ostart [OStart ORow]] [cstart [CStart CRow]].
    destruct (Row So Sc index oloop cloop ofuel cfuel initial acc mo mc [] mo2 [] mc2 ostart cstart out_view blocks tiles subs
      SetupAgree OStart CStart) as [observation [Observed Next]].
    + apply (row_constants_of root_candidate cstart blocks tiles subs Constants).
      * eapply preserved_trans;[exact ScKeeps|eapply bind_runtime_values_preserves_existing;exact CStart].
      * intros id Member;destruct (UnboundFresh id Member) as [_ [NotRow _]].
        rewrite (bind_values_outside _ _ _ _ CStart id ltac:(intros [E|[]];congruence));exact (ScUnbound id Member).
    + exact Ranges.
    + intros setup0 terms0 Pres0 Fold0 Len0;apply (TermsBudgetOk setup0 terms0);try assumption.
      eapply preserved_trans;[exact SoKeeps|eapply preserved_trans;[eapply bind_runtime_values_preserves_existing;exact OStart|exact Pres0]].
    + eapply views_avoid_extend;[|exact Avoid];eapply preserved_trans;[exact SoKeeps|eapply bind_runtime_values_preserves_existing;exact OStart].
    + eapply preserved_trans in StoreView;[exact StoreView|exact SoKeeps|eapply bind_runtime_values_preserves_existing;exact OStart].
    + exact StoreAllocation.
    + exact Relation.
    + lia.
    + lia.
    + exact CFuel.
    + exact ORow.
    + exact CRow.
    + exists [observation];split;[exact Observed|exact Next].
  - exists collected;split;[|exact Final].
    unfold fma_observe_outer;rewrite OriginalBind;cbn [bind_execution].
    rewrite ObservedSetup;cbn [bind_execution].
    rewrite OriginalBounds;cbn [bind_execution].
    exact Collected.
Qed.
Theorem kernel_step : forall env memory (original_fuel candidate_fuel ofuel cfuel:nat) original_values original_final
    candidate_values candidate_final out_view (blocks tiles subs:Z),
  views_avoid excluded views env ->
  env (shape_store_view shape)=Some (FloatingMemrefBinding Binary32 out_view) -> view_allocation out_view=excluded ->
  row_ranges iw candidate blocks tiles subs ->
  (forall root_fuel r0 root_env m0 setup terms,
    eval_instruction_prefix root_fuel iw cfg context (shape_prefix shape) env memory=Returned (r0,(root_env,m0)) ->
    existing_bindings_preserved root_env setup ->
    fma_observe_fold iw cfg context ofuel shape setup memory=Returned terms ->
    length terms=(Z.to_nat blocks*(Z.to_nat subs*length (shape_term_fmas shape)))%nat ->
    fma_terms_budget_ok terms) ->
  (forall fuel rest local final,
    eval_instruction_prefix fuel iw cfg context (shape_prefix shape++candidate_extra candidate) env memory=Returned (rest,(local,final)) ->
    root_constants local blocks tiles subs /\ forall id,In id kernel_unbound -> local id=None) ->
  (original_fuel<=ofuel)%nat -> (candidate_fuel<=cfuel)%nat -> (ofuel<=cfuel)%nat ->
  eval_region_in_context original_fuel iw cfg context ReturnExit [] (render_fma_source shape) env memory=Returned (original_values,original_final) ->
  eval_region_in_context candidate_fuel iw cfg context ReturnExit [] (render_fma_candidate shape candidate) env memory=
    Returned (candidate_values,candidate_final) ->
  exists observations,fma_observe_kernel iw cfg context ofuel shape env memory=Returned observations /\
    row_memory_relation excluded (config_byte_order cfg) memory observations original_final candidate_final.
Proof.
  intros env memory original_fuel candidate_fuel ofuel cfuel original_values original_final candidate_values candidate_final out_view
    blocks tiles subs Avoid StoreView StoreAllocation Ranges TermsBudgetOk RootFacts OriginalFuel CandidateFuel CFuel OriginalRun CandidateRun.
  unfold render_fma_source,render_fma_candidate,render_fma_kernel,fma_region_of in OriginalRun,CandidateRun.
  apply region_prefix_returned in OriginalRun as [o3 [original_local [original_state [OriginalPrefix OriginalEnd]]]].
  apply region_end_any in OriginalEnd as ->.
  apply prefix_app_returned in OriginalPrefix as [o1 [Ro [Mo1 [OriginalRoot OriginalLoop]]]].
  cbn [app] in OriginalLoop.
  apply region_prefix_returned in CandidateRun as [c3 [candidate_local [candidate_state [CandidatePrefix CandidateEnd]]]].
  apply region_end_any in CandidateEnd as ->.
  apply prefix_app_returned in CandidatePrefix as [c1 [Rc1 [Mc1 [CandidateRoot CandidateRest]]]].
  apply prefix_app_returned in CandidateRest as [c2 [Rc [Mc2 [CandidateExtra CandidateLoop]]]].
  destruct (prefix_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ CandidateRoot OriginalRoot) as [-> ->].
  destruct (transport_prefix _ _ _ _ _ excluded views env memory memory _ _ _ PrefixChecked ltac:(intros ? ?;reflexivity) Avoid OriginalRoot)
    as [-> _].
  pose proof (readonly_prefix_memory _ _ _ _ _ _ _ _ _ _ ExtraReadonly CandidateExtra) as ->.
  assert (RootAgree:forall id,(id<base)%nat -> Rc id=Ro id).
  { intros id Below;apply (actual_prefix_outside_results _ _ _ _ _ _ _ _ _ _ CandidateExtra id);intros Inside;exact (ExtraFresh id Inside Below). }
  destruct (RootFacts candidate_fuel c2 Rc memory ltac:(rewrite prefix_app,CandidateRoot;cbn [bind_execution];exact CandidateExtra))
    as [Constants Unbound].
  assert (RoKeeps:existing_bindings_preserved env Ro) by (eapply prefix_preserved;exact OriginalRoot).
  assert (RoAvoid:views_avoid excluded views Ro) by (eapply views_avoid_extend;[exact RoKeeps|exact Avoid]).
  pose proof (prefix_remaining_le _ _ _ _ _ _ _ _ _ _ OriginalRoot) as O1.
  pose proof (prefix_remaining_le _ _ _ _ _ _ _ _ _ _ CandidateRoot) as C1.
  pose proof (prefix_remaining_le _ _ _ _ _ _ _ _ _ _ CandidateExtra) as C2.
  apply single_prefix_run in OriginalLoop as [oloop [-> [-> OriginalLoopRun]]].
  apply single_prefix_run in CandidateLoop as [cloop [-> [-> CandidateLoopRun]]].
  apply void_loop_run in OriginalLoopRun as [-> [lower [upper [step [ocount [OriginalBounds [Positive [OCount OriginalSteps]]]]]]]].
  apply void_loop_run in CandidateLoopRun as [-> [lower' [upper' [step' [ccount [CandidateBounds [_ [_ CandidateSteps]]]]]]]].
  rewrite (loop_bounds_transport iw (below base) (shape_outer shape) Rc Ro RootAgree ltac:(header_id) ltac:(header_id) ltac:(header_id))
    in CandidateBounds.
  rewrite OriginalBounds in CandidateBounds;injection CandidateBounds as <- <- <-.
  destruct (void_steps_lockstep _ _ (row_memory_relation excluded (config_byte_order cfg) memory)
    (fma_observe_outer iw cfg context ofuel shape Ro memory) upper step lower ocount ccount memory memory
    original_state candidate_state [] ofuel OriginalSteps CandidateSteps ltac:(lia) (row_relation_initial _ _ _))
    as [collected [Collected Final]].
  - intros index acc mo mc mo2 mc2 _ Relation [ostart [OStart ORow]] [cstart [CStart CRow]].
    destruct (outer_step Ro Rc index oloop cloop ofuel cfuel memory acc mo mc [] mo2 [] mc2 ostart cstart out_view blocks tiles subs
      RootAgree Constants Ranges (fun setup0 terms0 Pres0 Fold0 Len0=>TermsBudgetOk original_fuel _ Ro memory setup0 terms0 OriginalRoot Pres0 Fold0 Len0)
      Unbound RoAvoid ltac:(apply RoKeeps,StoreView) StoreAllocation OStart CStart Relation
      ltac:(lia) ltac:(lia) CFuel ORow CRow) as [pieces [Observed Next]].
    exists pieces;split;[exact Observed|exact Next].
  - exists collected;split;[|exact Final].
    unfold fma_observe_kernel.
    rewrite (prefix_complete_more_fuel _ _ _ _ _ _ _ _ _ _ _ OriginalFuel OriginalRoot);cbn [bind_execution].
    rewrite OriginalBounds;cbn [bind_execution].
    exact Collected.
Qed.
End Kernel.
