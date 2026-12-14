(** * One output row of the original and the reassociated candidate.
    Both rows run the same setup and post instructions in environments that
    agree on every original identity, and memories that agree except the
    output allocation. The original fold binds the serial FMA chain of the
    observed operands; the candidate tile and join tree bind the reassociated
    value of the same operands. Both store to the slot the observer reports,
    and the stored words are within the policy limit of that slot. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Analyses.numerics Require Import ReassociatedFmaChains.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingBits FloatingNumericalBudget ExecutionOutcome RuntimeBinding RuntimeTypes
  RuntimeMemory Structured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext.
From Kcert.Spec.problem Require Import FloatingObservation NumericalObservation.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.execution Require Import IterationFootprints RuntimeResultReadFrames ScopedStructuredRenaming StructuredBindingFrame.
From Kcert.Analyses.samefusion Require Import SameIndexTransport.
From Kcert.Forms.reassociate_fma_carries Require Import Syntax Observer FoldSteps Chains ScopedPrefix MemoryTransport TreeSemantics
  CandidateSyntax LaneRun BindingBudget Provenance ObserverTransport ObserverLength ObserverFuel SimulationSupport RowSupport.
Import ListNotations.
Open Scope Z_scope.

Definition below (base:nat) (id:nat) := (id<base)%nat.
Definition post_scope (base:nat) (shape:fma_source_shape) (id:nat) := (id<base)%nat /\ id<>shape_fold_result shape.
(** Original identities the row simulation reads directly. *)
Definition fma_shape_ids (shape:fma_source_shape) :=
  [loop_lower (shape_fold shape);loop_upper (shape_fold shape);loop_step (shape_fold shape);loop_induction (shape_fold shape);
   shape_fold_carry shape;shape_fold_initial shape;shape_fold_result shape;
   loop_induction (shape_sub shape);shape_sub_carry shape;loop_lower (shape_sub shape);loop_upper (shape_sub shape);
   loop_step (shape_sub shape);loop_induction (shape_row shape)]++
  flat_map (fun '(_,l,r)=>[l;r]) (shape_term_fmas shape).
Definition fma_observation_limit (observation:fma_slot_observation) : Z :=
  let terms:=map fma_term_word (observed_terms observation) in
  if terms_finiteb terms then reassociated_fma_limit (length terms) (term_units_norm terms) else 0.
Definition fp32_output_slot excluded (slot:floating_output_slot) :=
  output_format slot=Binary32 /\ output_allocation slot=excluded /\ exists k,output_offset slot=4*k.
(** Memories after a prefix of the rows, against the caller memory [initial]. *)
Definition row_memory_relation excluded order initial (observations:list fma_slot_observation) original candidate :=
  memories_agree_except excluded original initial /\ memories_agree_except excluded candidate initial /\
  Forall (fun observation=>fp32_output_slot excluded (observed_slot observation)) observations /\
  numerical_memory_observation order (map observed_slot observations) (latest_budget fma_observation_limit observations) original candidate.

Lemma row_relation_initial : forall excluded order initial,
  row_memory_relation excluded order initial [] initial initial.
Proof.
  intros excluded order initial;split;[intros ? ?;reflexivity|];split;[intros ? ?;reflexivity|];split;[constructor|].
  split;[apply memory_headers_equiv_refl|];split;[|intros slot []].
  intros id address _;destruct (initial id);[reflexivity|exact I].
Qed.

(** ** Paired straight-line instructions *)
Lemma paired_prefix : forall iw cfg context instructions scope excluded views candidate_fuel original_fuel ofuel
    candidate original candidate_memory original_memory initial_memory
    candidate_rest candidate_local candidate_final original_rest original_local original_final,
  check_execution_context iw context=Returned tt ->
  scoped_prefix scope (fun id=>id) instructions instructions -> forallb (transport_instructionb views) instructions=true ->
  (forall id,scope id -> candidate id=original id) -> (forall id,In id views -> scope id) ->
  views_avoid excluded views original ->
  memories_agree_except excluded candidate_memory original_memory -> memories_agree_except excluded original_memory initial_memory ->
  (original_fuel<=ofuel)%nat ->
  eval_instruction_prefix candidate_fuel iw cfg context instructions candidate candidate_memory=
    Returned (candidate_rest,(candidate_local,candidate_final)) ->
  eval_instruction_prefix original_fuel iw cfg context instructions original original_memory=
    Returned (original_rest,(original_local,original_final)) ->
  candidate_final=candidate_memory /\ original_final=original_memory /\
  (forall id,scope id -> candidate_local id=original_local id) /\
  exists rest,eval_instruction_prefix ofuel iw cfg context instructions original initial_memory=Returned (rest,(original_local,initial_memory)).
Proof.
  intros iw cfg context instructions scope excluded views candidate_fuel original_fuel ofuel candidate original candidate_memory
    original_memory initial_memory candidate_rest candidate_local candidate_final original_rest original_local original_final
    Context Scoped Checked Agree Views Avoid CandidateMemory InitialMemory Fuel CandidateRun OriginalRun.
  assert (CandidateAvoid:views_avoid excluded views candidate).
  { eapply views_avoid_agree;[exact Avoid|intros id Inside;apply Agree,Views,Inside]. }
  destruct (prefix_transport _ _ _ _ _ scope excluded views candidate original _ _ _ _ _ Context Scoped
    (fun id Inside=>Agree id Inside) Checked CandidateMemory CandidateAvoid CandidateRun) as [-> [_ [after [Moved Related]]]].
  destruct (prefix_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Moved OriginalRun) as [<- <-].
  split;[reflexivity|];split;[reflexivity|];split;[intros id Inside;exact (Related id Inside)|].
  destruct (transport_prefix _ _ _ _ _ _ _ _ _ initial_memory _ _ _ Checked InitialMemory Avoid OriginalRun) as [_ Initial].
  eexists;exact (prefix_complete_more_fuel _ _ _ _ _ _ _ _ _ _ _ Fuel Initial).
Qed.

Lemma bind_one_agree : forall scope candidate original id value candidate_next original_next,
  (forall other,scope other -> candidate other=original other) ->
  bind_runtime_values candidate [id] [value]=Returned candidate_next ->
  bind_runtime_values original [id] [value]=Returned original_next ->
  forall other,scope other -> candidate_next other=original_next other.
Proof.
  intros scope candidate original id value candidate_next original_next Agree Candidate Original other Inside.
  destruct (Nat.eq_dec other id) as [->|Different].
  - rewrite (bind_singleton_lookup _ _ _ _ Candidate),(bind_singleton_lookup _ _ _ _ Original);reflexivity.
  - rewrite (bind_values_outside _ _ _ _ Candidate other ltac:(intros [E|[]];congruence)),
      (bind_values_outside _ _ _ _ Original other ltac:(intros [E|[]];congruence)).
    apply Agree,Inside.
Qed.
Lemma bind_one_swap : forall env id value other next,
  bind_runtime_values env [id] [value]=Returned next ->
  exists swapped,bind_runtime_values env [id] [other]=Returned swapped /\ forall x,x<>id -> swapped x=next x.
Proof.
  intros env id value other next Bind;cbn in Bind|-*;unfold bind_fresh in Bind|-*.
  destruct (env id);[discriminate|];cbn in Bind|-*;inversion Bind;subst.
  eexists;split;[reflexivity|];intros x Other;cbn;destruct (Nat.eqb x id) eqn:Same;[apply Nat.eqb_eq in Same;congruence|reflexivity].
Qed.
Lemma bind_values_length : forall ids env values next,
  bind_runtime_values env ids values=Returned next -> length ids=length values.
Proof.
  induction ids as [|id ids IH];intros env [|value values] next Bind;cbn in Bind;try discriminate;[reflexivity|].
  destruct (bind_fresh env id value);cbn [bind_execution] in Bind;try discriminate;cbn;f_equal;eapply IH;exact Bind.
Qed.
Lemma preserved_trans : forall first middle last,
  existing_bindings_preserved first middle -> existing_bindings_preserved middle last -> existing_bindings_preserved first last.
Proof. intros first middle last A B id value E;apply B,A,E. Qed.
Lemma prefix_preserved : forall instructions fuel iw cfg context env memory remaining local final,
  eval_instruction_prefix fuel iw cfg context instructions env memory=Returned (remaining,(local,final)) ->
  existing_bindings_preserved env local.
Proof. intros;intros id value E;eapply instruction_prefix_preserves_existing;eassumption. Qed.
Lemma join_bind_ext : forall first second tree,
  (forall leaf,In leaf (join_leaves tree) -> first leaf=second leaf) -> join_bind first tree=join_bind second tree.
Proof.
  intros first second tree;induction tree as [leaf|left IHl right IHr];intros Same;cbn.
  - apply Same;left;reflexivity.
  - rewrite IHl,IHr;[reflexivity| |];intros leaf Inside;apply Same;cbn;apply in_or_app;[right|left];exact Inside.
Qed.
Lemma store_view_cases : forall iw cfg ctx memory binding args value final,
  eval_runtime_memref_store iw cfg ctx memory binding args value=Returned final ->
  (exists view scalar,binding=MemrefBinding view /\ value=ScalarBinding scalar) \/
  (exists format view,binding=FloatingMemrefBinding format view).
Proof.
  intros iw cfg ctx memory binding args value final Store;unfold eval_runtime_memref_store,traced_runtime_memref_store in Store.
  destruct binding as [scalar|view|floating|format view];cbn [runtime_view_check] in Store;try discriminate.
  - left;destruct value as [scalar|view'|floating|format view'];cbn in Store;try discriminate;exists view,scalar;auto.
  - right;exists format,view;reflexivity.
Qed.

Lemma prefix_remaining_le : forall instructions fuel iw cfg context env memory remaining local final,
  eval_instruction_prefix fuel iw cfg context instructions env memory=Returned (remaining,(local,final)) -> (remaining<=fuel)%nat.
Proof.
  induction instructions as [|instruction following IH];intros fuel iw cfg context env memory remaining local final Run;
    cbn [eval_instruction_prefix] in Run;[inversion Run;lia|].
  destruct (check_execution_context iw context) as [[]| | | |];cbn [bind_execution] in Run;try discriminate.
  destruct fuel as [|fuel];[discriminate|].
  destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) instruction env memory)
    as [[next state]| | | |];cbn [bind_execution] in Run;try discriminate.
  apply IH in Run;lia.
Qed.

Lemma lookup_scalars_agree : forall (scope:nat->Prop) ids first second,
  Forall scope ids -> (forall id,scope id -> first id=second id) -> lookup_scalars first ids=lookup_scalars second ids.
Proof.
  intros scope ids first second Inside Agree;induction Inside as [|id ids Head Tail IH];[reflexivity|].
  cbn;rewrite (Agree id Head),IH;reflexivity.
Qed.

Lemma lookup_binding_some : forall env id value,lookup_binding env id=Returned value -> env id=Some value.
Proof. intros env id value Lookup;unfold lookup_binding in Lookup;destruct (env id) as [[]|];inversion Lookup;reflexivity. Qed.

Section Row.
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

Let lanes:=Z.of_nat (length (candidate_lanes candidate)).
(** Values of the candidate row environment at the start of the row. *)
Record row_constants (env:runtime_environment) (blocks tiles subs:Z) := {
  row_lower:env (loop_lower (shape_fold shape))=Some (ScalarBinding (Bits Index 0));
  row_upper:env (loop_upper (shape_fold shape))=Some (ScalarBinding (Bits Index blocks));
  row_fold_step:env (loop_step (shape_fold shape))=Some (ScalarBinding (Bits Index 1));
  row_sub_lower:env (loop_lower (shape_sub shape))=Some (ScalarBinding (Bits Index 0));
  row_sub_upper:env (loop_upper (shape_sub shape))=Some (ScalarBinding (Bits Index subs));
  row_sub_step:env (loop_step (shape_sub shape))=Some (ScalarBinding (Bits Index 1));
  row_initial:env (shape_fold_initial shape)=Some (fp32_binding 0);
  row_tiles:env (candidate_tiles candidate)=Some (ScalarBinding (Bits Index tiles));
  row_width:env (candidate_width candidate)=Some (ScalarBinding (Bits Index (32*lanes)));
  row_thirty_two:env (candidate_thirty_two candidate)=Some (ScalarBinding (Bits Index 32));
  row_offsets:forall j lane,In (j,lane) (candidate_lane_list candidate) -> env (lane_offset lane)=Some (ScalarBinding (Bits Index (32*j)));
  row_inner:forall prior j lane rest (Split:candidate_lane_list candidate=prior++(j,lane)::rest),
    forall id,In id (static_inner _ _ _ _ _ (Static prior j lane rest Split)) -> env id=None;
  row_original_inner:forall id,In id original_inner -> env id=None /\ id<>loop_induction (shape_fold shape) /\ id<>shape_fold_carry shape;
  row_index:env (loop_induction (shape_fold shape))=None;
  row_carry:env (shape_fold_carry shape)=None
}.
Record row_ranges (blocks tiles subs:Z) := {
  range_blocks:0<blocks; range_tiles:0<=tiles; range_cover:blocks<=tiles*lanes;
  range_width:tiles*(32*lanes)+32*lanes<scalar_modulus iw Index;
  range_blocks_half:blocks<scalar_half iw Index; range_tiles_half:tiles<scalar_half iw Index;
  range_subs:0<=subs<scalar_half iw Index;
  range_lanes:(1<=length (candidate_lanes candidate))%nat
}.

Lemma shape_id_below : forall id,In id (fma_shape_ids shape) -> (id<base)%nat.
Proof. intros id Inside;rewrite Forall_forall in ShapeIds;exact (ShapeIds id Inside). Qed.
Lemma fmas_below : Forall (fun '(_,l,r)=>below base l /\ below base r) (shape_term_fmas shape).
Proof.
  apply Forall_forall;intros [[next l] r] Inside;split;
    (apply shape_id_below;unfold fma_shape_ids;apply in_or_app;right;apply in_flat_map;exists (next,l,r);split;[exact Inside|cbn;auto]).
Qed.
Ltac below_id:=apply shape_id_below;unfold fma_shape_ids;apply in_or_app;left;cbn;tauto.

(** Block observations at agreeing environments and memories coincide. *)
Lemma observe_block_agree : forall fuel first second first_memory second_memory b,
  (forall id,(id<base)%nat -> first id=second id) ->
  memories_agree_except excluded first_memory second_memory ->
  views_avoid excluded views first -> views_avoid excluded views second ->
  match fma_observe_block iw cfg context fuel shape first first_memory b with Returned l=>l | _=>[] end=
  match fma_observe_block iw cfg context fuel shape second second_memory b with Returned l=>l | _=>[] end.
Proof.
  intros fuel first second first_memory second_memory b Agree Memory FirstAvoid SecondAvoid.
  assert (Views:forall id,In id views -> below base id) by (intros id Inside;exact (proj1 (ViewsScoped id Inside))).
  destruct (fma_observe_block iw cfg context fuel shape first first_memory b) as [terms| | | |] eqn:First.
  1:{ rewrite (observe_block_transport iw cfg context fuel shape (below base) excluded views first second first_memory second_memory b terms
      Context BlockScoped TermScoped ltac:(below_id) ltac:(below_id) ltac:(below_id) ltac:(below_id) ltac:(below_id) ltac:(below_id)
      ltac:(below_id) fmas_below Agree ObservedChecked Views Memory FirstAvoid First);reflexivity. }
  all:destruct (fma_observe_block iw cfg context fuel shape second second_memory b) as [terms| | | |] eqn:Second;try reflexivity;
      rewrite (observe_block_transport iw cfg context fuel shape (below base) excluded views second first second_memory first_memory b terms
        Context BlockScoped TermScoped ltac:(below_id) ltac:(below_id) ltac:(below_id) ltac:(below_id) ltac:(below_id) ltac:(below_id)
        ltac:(below_id) fmas_below ltac:(intros id Inside;symmetry;apply Agree,Inside) ObservedChecked Views
        (memories_agree_except_sym _ _ _ Memory) SecondAvoid Second) in First;discriminate.
Qed.

Theorem row_step : forall outer_original outer_candidate row (original_fuel candidate_fuel ofuel cfuel:nat) initial observations
    original_memory candidate_memory original_values original_final candidate_values candidate_final original_start candidate_start
    out_view (blocks tiles subs:Z),
  (forall id,(id<base)%nat -> outer_candidate id=outer_original id) ->
  bind_runtime_values outer_original [loop_induction (shape_row shape)] [ScalarBinding (make_bits iw Index row)]=Returned original_start ->
  bind_runtime_values outer_candidate [loop_induction (shape_row shape)] [ScalarBinding (make_bits iw Index row)]=Returned candidate_start ->
  row_constants candidate_start blocks tiles subs -> row_ranges blocks tiles subs ->
  (forall setup terms,
    existing_bindings_preserved original_start setup ->
    fma_observe_fold iw cfg context ofuel shape setup initial=Returned terms ->
    length terms=(Z.to_nat blocks*(Z.to_nat subs*length (shape_term_fmas shape)))%nat ->
    fma_terms_budget_ok terms) ->
  views_avoid excluded views original_start ->
  original_start (shape_store_view shape)=Some (FloatingMemrefBinding Binary32 out_view) -> view_allocation out_view=excluded ->
  row_memory_relation excluded (config_byte_order cfg) initial observations original_memory candidate_memory ->
  (original_fuel<=ofuel)%nat -> (candidate_fuel<=cfuel)%nat -> (ofuel<=cfuel)%nat ->
  eval_region_in_context original_fuel iw cfg context YieldExit [] (render_fma_row_body shape [render_fma_fold shape])
    original_start original_memory=Returned (original_values,original_final) ->
  eval_region_in_context candidate_fuel iw cfg context YieldExit []
    (render_fma_row_body shape (render_candidate_tile shape candidate::candidate_tree candidate))
    candidate_start candidate_memory=Returned (candidate_values,candidate_final) ->
  exists observation,fma_observe_row iw cfg context ofuel shape outer_original initial row=Returned [observation] /\
    row_memory_relation excluded (config_byte_order cfg) initial (observations++[observation]) original_final candidate_final.
Proof.
  intros outer_original outer_candidate row original_fuel candidate_fuel ofuel cfuel initial observations original_memory candidate_memory
    original_values original_final candidate_values candidate_final original_start candidate_start out_view blocks tiles subs
    OuterAgree OriginalBind CandidateBind Constants Ranges TermsBudgetOk Avoid StoreView StoreAllocation
    [OriginalInitial [CandidateInitial [Slots Numerical]]] OriginalFuel CandidateFuel CFuel OriginalRun CandidateRun.
  destruct Ranges as [Blocks Tiles Cover Width BlocksHalf TilesHalf Subs LaneCount].
  assert (Views:forall id,In id views -> below base id) by (intros id Inside;exact (proj1 (ViewsScoped id Inside))).
  assert (StartAgree:forall id,below base id -> candidate_start id=original_start id).
  { eapply bind_one_agree;[exact OuterAgree|exact CandidateBind|exact OriginalBind]. }
  assert (CandidateMemory:memories_agree_except excluded candidate_memory original_memory).
  { eapply memories_agree_except_trans;[exact CandidateInitial|apply memories_agree_except_sym;exact OriginalInitial]. }
  (* split both rows *)
  unfold render_fma_row_body,fma_region_of in OriginalRun,CandidateRun.
  apply region_prefix_returned in OriginalRun as [o4 [original_local [original_state [OriginalPrefix OriginalEnd]]]].
  apply region_end_returned in OriginalEnd as [_ ->].
  apply prefix_app_returned in OriginalPrefix as [o1 [So [Mo1 [OriginalSetup OriginalRest]]]].
  apply prefix_app_returned in OriginalRest as [o2 [Fo [Mo2 [OriginalFold OriginalRest]]]].
  apply prefix_app_returned in OriginalRest as [o3 [Po [Mo3 [OriginalPost OriginalStore]]]].
  apply region_prefix_returned in CandidateRun as [c4 [candidate_local [candidate_state [CandidatePrefix CandidateEnd]]]].
  apply region_end_returned in CandidateEnd as [_ ->].
  apply prefix_app_returned in CandidatePrefix as [c1 [Sc [Mc1 [CandidateSetup CandidateRest]]]].
  change ((render_candidate_tile shape candidate::candidate_tree candidate)++shape_row_post shape++
    [StoreInstruction (shape_store_view shape) (shape_fold_result shape) (shape_store_indices shape)]) with
    ([render_candidate_tile shape candidate]++(candidate_tree candidate++shape_row_post shape++
    [StoreInstruction (shape_store_view shape) (shape_fold_result shape) (shape_store_indices shape)])) in CandidateRest.
  apply prefix_app_returned in CandidateRest as [c2 [Tc [Mc2 [CandidateTile CandidateRest]]]].
  apply prefix_app_returned in CandidateRest as [c3 [Fc [Mc3 [CandidateTree CandidateRest]]]].
  apply prefix_app_returned in CandidateRest as [c5 [Pc [Mc5 [CandidatePost CandidateStore]]]].
  (* fuel bookkeeping *)
  pose proof (prefix_remaining_le _ _ _ _ _ _ _ _ _ _ OriginalSetup) as F1.
  (* setup *)
  destruct (paired_prefix iw cfg context (shape_row_setup shape) (below base) excluded views candidate_fuel original_fuel ofuel
    candidate_start original_start candidate_memory original_memory initial _ _ _ _ _ _ Context SetupScoped SetupChecked
    StartAgree Views Avoid CandidateMemory OriginalInitial OriginalFuel CandidateSetup OriginalSetup)
    as [-> [-> [SetupAgree [setup_rest ObservedSetup]]]].
  pose proof (prefix_preserved _ _ _ _ _ _ _ _ _ _ CandidateSetup) as CandidateKeeps.
  pose proof (prefix_preserved _ _ _ _ _ _ _ _ _ _ OriginalSetup) as OriginalKeeps.
  pose proof (prefix_remaining_le _ _ _ _ _ _ _ _ _ _ CandidateSetup) as C1.
  assert (SetupOutside:forall id,~In id (runtime_prefix_result_ids (shape_row_setup shape)) -> Sc id=candidate_start id).
  { intros id Outside;exact (actual_prefix_outside_results _ _ _ _ _ _ _ _ _ _ CandidateSetup id Outside). }
  destruct Constants as [CLower CUpper CStep CSubLower CSubUpper CSubStep CInitial CTiles CWidth CThirtyTwo COffsets CInner COriginalInner CIndex CCarry].
  assert (ScInitial:Sc (shape_fold_initial shape)=Some (fp32_binding 0)) by (apply CandidateKeeps,CInitial).
  (* original fold *)
  apply single_prefix_run in OriginalFold as [ofold [-> [-> OriginalFoldRun]]].
  destruct (original_fold iw cfg context Context shape block_support Block term_support Term ofold ofuel So original_memory Fo Mo2
    ltac:(lia) OriginalFoldRun) as [-> [init [terms [SoInitial [ObservedFold FoldBind]]]]].
  assert (Init:init=fp32_binding 0).
  { rewrite <- (SetupAgree (shape_fold_initial shape) ltac:(below_id)),ScInitial in SoInitial;congruence. }
  subst init.
  (* candidate tile *)
  apply single_prefix_run in CandidateTile as [ctile [-> [-> CandidateTileRun]]].
  destruct (tile_loop_run iw cfg context Context shape candidate block_support term_support Block Term original_inner bound all Static
    Sc candidate_memory ctile cfuel Tc Mc2 (fp32_binding 0) blocks tiles TileBound CarryBound AllBound Results TileFree CarryFree Distinct
    ltac:(intros prior j lane rest Split id I;rewrite SetupOutside;[exact (CInner prior j lane rest Split id I)|];
      intros R;exact (proj2 (proj2 (proj2 (SetupAvoids id R))) prior j lane rest Split I))
    ltac:(intros id I;rewrite SetupOutside;[exact (COriginalInner id I)|];intros R;exact (proj1 (SetupAvoids id R) I))
    ltac:(rewrite SetupOutside;[exact CIndex|];intros R;exact (proj1 (proj2 (SetupAvoids _ R)) eq_refl))
    ltac:(rewrite SetupOutside;[exact CCarry|];intros R;exact (proj1 (proj2 (proj2 (SetupAvoids _ R))) eq_refl))
    IndexCarry
    ltac:(intros j lane Inside;split;[apply CandidateKeeps,COffsets,Inside|exact (OffsetsOut j lane Inside)])
    ltac:(apply CandidateKeeps,CLower) ltac:(apply CandidateKeeps,CTiles) ltac:(apply CandidateKeeps,CStep) ScInitial
    ltac:(apply CandidateKeeps,CWidth) WidthOut ltac:(apply CandidateKeeps,CThirtyTwo) ThirtyTwoOut
    ltac:(apply CandidateKeeps,CUpper) UpperOut Blocks Tiles Width
    ltac:(assert (scalar_half iw Index<=scalar_modulus iw Index) by (unfold scalar_half,scalar_modulus;apply Z.pow_le_mono_r;lia);lia)
    TilesHalf CandidateTileRun ltac:(lia)) as [-> [finals [TileBind Finals]]].
  (* the join tree *)
  pose proof (bind_values_length _ _ _ _ TileBind) as FullsLength.
  assert (FinalsLength:length finals=length (candidate_lanes candidate)).
  { rewrite Finals,length_map;unfold candidate_lane_list,tile_indices;rewrite length_combine,length_map,length_seq,Nat2Z.id;lia. }
  set (value:=fun l:nat=>fma_bind_chain (fp32_binding 0)
    (lane_terms iw cfg context shape Sc candidate_memory cfuel lanes blocks tiles (Z.of_nat l))).
  assert (ListNth:forall l,(l<length (candidate_lanes candidate))%nat ->
    exists lane,nth_error (candidate_lane_list candidate) l=Some (Z.of_nat l,lane)).
  { intros l Range;destruct (nth_error (candidate_lanes candidate) l) as [lane|] eqn:Lane;
      [|apply nth_error_None in Lane;lia].
    exists lane;unfold candidate_lane_list,tile_indices;rewrite Nat2Z.id.
    exact (combine_indices_nth_error _ 0 l lane Lane). }
  assert (FullValues:forall l,(l<length (candidate_fulls candidate))%nat -> Tc (nth l (candidate_fulls candidate) 0%nat)=Some (value l)).
  { intros l Range;rewrite (bind_values_lookup _ _ _ _ FullsDistinct TileBind l Range).
    destruct (ListNth l ltac:(lia)) as [lane Nth].
    rewrite Finals;erewrite nth_error_nth;[reflexivity|].
    rewrite nth_error_map,Nth;reflexivity. }
  destruct (join_tree_execution _ _ _ _ value _ _ _ _ _ _ _ _ _ Tree FullsDistinct FullValues CandidateTree)
    as [[-> JoinValue] TreeKeeps].
  pose proof (describe_join_tree_leaves _ _ _ _ Tree) as Leaves.
  rewrite FullsLength,FinalsLength in Leaves.
  (* post *)
  assert (FoldAgree:forall id,post_scope base shape id -> Fc id=Fo id).
  { intros id [Below Other].
    rewrite (bind_values_outside _ _ _ _ FoldBind id ltac:(intros [E|[]];congruence)).
    assert (NotFull:~In id (candidate_fulls candidate)).
    { intros Inside;destruct (FreshResults id ltac:(apply in_or_app;left;exact Inside));[congruence|lia]. }
    assert (NotTree:~In id (runtime_prefix_result_ids (candidate_tree candidate))).
    { intros Inside;destruct (FreshResults id ltac:(apply in_or_app;right;exact Inside));[congruence|lia]. }
    rewrite (actual_prefix_outside_results _ _ _ _ _ _ _ _ _ _ CandidateTree id NotTree).
    rewrite (bind_values_outside _ _ _ _ TileBind id NotFull).
    apply SetupAgree;exact Below. }
  assert (FoKeeps:existing_bindings_preserved original_start Fo).
  { eapply preserved_trans;[exact OriginalKeeps|eapply bind_runtime_values_preserves_existing;exact FoldBind]. }
  assert (FoAvoid:views_avoid excluded views Fo) by (eapply views_avoid_extend;[exact FoKeeps|exact Avoid]).
  assert (SoAvoid:views_avoid excluded views So) by (eapply views_avoid_extend;[exact OriginalKeeps|exact Avoid]).
  assert (ScAvoid:views_avoid excluded views Sc).
  { eapply views_avoid_agree;[exact SoAvoid|intros id Inside;apply SetupAgree,Views,Inside]. }
  pose proof (prefix_remaining_le _ _ _ _ _ _ _ _ _ _ OriginalSetup) as O1.
  destruct (paired_prefix iw cfg context (shape_row_post shape) (post_scope base shape) excluded views c3 ofold ofuel
    Fc Fo candidate_memory original_memory initial _ _ _ _ _ _ Context PostScoped PostChecked FoldAgree ViewsScoped FoAvoid
    CandidateMemory OriginalInitial ltac:(lia) CandidatePost OriginalPost)
    as [-> [-> [PostAgree [post_rest ObservedPost]]]].
  (* the observed operands *)
  assert (SoConstant:forall id binding,candidate_start id=Some binding -> (id<base)%nat -> So id=Some binding).
  { intros id binding Bound Below;rewrite <- (SetupAgree id Below);apply CandidateKeeps,Bound. }
  pose proof (observe_fold_transport iw cfg context ofuel shape (below base) excluded views So So original_memory initial terms Context
    BlockScoped TermScoped ltac:(below_id) ltac:(below_id) ltac:(below_id) ltac:(below_id) ltac:(below_id) ltac:(below_id)
    ltac:(below_id) ltac:(below_id) ltac:(below_id) ltac:(below_id) fmas_below
    ltac:(intros;reflexivity) ObservedChecked Views OriginalInitial SoAvoid ObservedFold) as InitialFold.
  set (L:=fun b=>match fma_observe_block iw cfg context ofuel shape So initial b with Returned l=>l | _=>[] end).
  assert (TermsConcat:terms=concat (map L (tile_indices blocks)) /\
    forall b,0<=b<blocks -> exists l,fma_observe_block iw cfg context ofuel shape So initial b=Returned l).
  { pose proof InitialFold as Collected;unfold fma_observe_fold in Collected.
    rewrite (constant_loop_bounds iw So (shape_fold shape) blocks ltac:(lia)
      (SoConstant _ _ CLower ltac:(below_id)) (SoConstant _ _ CUpper ltac:(below_id)) (SoConstant _ _ CStep ltac:(below_id))) in Collected.
    cbn [bind_execution] in Collected;exact (fma_collect_concat _ _ _ _ Collected). }
  destruct TermsConcat as [TermsConcat BlocksReturn].
  assert (TermsLen:length terms=(Z.to_nat blocks*(Z.to_nat subs*length (shape_term_fmas shape)))%nat).
  { exact (observe_fold_length iw cfg context ofuel shape So initial terms blocks subs
      (SoConstant _ _ CLower ltac:(below_id)) (SoConstant _ _ CUpper ltac:(below_id)) (SoConstant _ _ CStep ltac:(below_id))
      (SoConstant _ _ CSubLower ltac:(below_id)) (SoConstant _ _ CSubUpper ltac:(below_id)) (SoConstant _ _ CSubStep ltac:(below_id))
      ltac:(lia) Subs InitialFold). }
  assert (TermsBudget:fma_terms_budget_ok (concat (map L (tile_indices blocks)))).
  { rewrite <- TermsConcat;exact (TermsBudgetOk So terms OriginalKeeps InitialFold TermsLen). }
  assert (Values:forall l,In l (join_leaves tree) -> value l=fma_bind_chain (fp32_binding 0)
    (concat (map (fun t=>if t*Z.of_nat (length (candidate_lanes candidate))+Z.of_nat l<?blocks then
      L (t*Z.of_nat (length (candidate_lanes candidate))+Z.of_nat l) else []) (tile_indices tiles)))).
  { intros l _;unfold value,lane_terms;f_equal;f_equal;apply map_ext_in;intros t Tile;unfold lane_block_terms.
    fold lanes;destruct (t*lanes+Z.of_nat l<?blocks) eqn:Less;[|reflexivity].
    apply Z.ltb_lt in Less;apply tile_indices_in in Tile.
    rewrite (observe_block_agree cfuel Sc So candidate_memory initial _ SetupAgree CandidateInitial ScAvoid SoAvoid).
    destruct (BlocksReturn (t*lanes+Z.of_nat l) ltac:(unfold lanes;lia)) as [pieces Observed].
    unfold L;rewrite Observed,(observe_block_more_fuel _ _ _ _ _ _ _ _ _ _ CFuel Observed);reflexivity. }
  (* the candidate store *)
  apply single_prefix_run in CandidateStore as [cstore [-> [_ CandidateStoreRun]]].
  apply single_prefix_run in OriginalStore as [ostore [-> [_ OriginalStoreRun]]].
  assert (PoKeeps:existing_bindings_preserved original_start Po).
  { eapply preserved_trans;[exact FoKeeps|eapply prefix_preserved;exact OriginalPost]. }
  assert (PoView:Po (shape_store_view shape)=Some (FloatingMemrefBinding Binary32 out_view)) by (apply PoKeeps,StoreView).
  pose proof (Forall_inv StoreIds) as ViewScope;pose proof (Forall_inv_tail StoreIds) as IndexScopes.
  assert (PcView:Pc (shape_store_view shape)=Some (FloatingMemrefBinding Binary32 out_view)) by (rewrite PostAgree;[exact PoView|exact ViewScope]).
  assert (Arguments:lookup_scalars Pc (shape_store_indices shape)=lookup_scalars Po (shape_store_indices shape)).
  { eapply lookup_scalars_agree;[exact IndexScopes|exact PostAgree]. }
  assert (PcValue:Pc (shape_fold_result shape)=Some (join_bind value tree)).
  { rewrite (actual_prefix_outside_results _ _ _ _ _ _ _ _ _ _ CandidatePost _ PostKeeps);exact JoinValue. }
  assert (PoValue:Po (shape_fold_result shape)=Some (fma_bind_chain (fp32_binding 0) terms)).
  { rewrite (actual_prefix_outside_results _ _ _ _ _ _ _ _ _ _ OriginalPost _ PostKeeps);exact (bind_singleton_lookup _ _ _ _ FoldBind). }
  unfold eval_instruction_in_context in CandidateStoreRun,OriginalStoreRun;rewrite Context in CandidateStoreRun,OriginalStoreRun.
  cbn [bind_execution] in CandidateStoreRun,OriginalStoreRun.
  unfold lookup_runtime_view in CandidateStoreRun,OriginalStoreRun;rewrite PcView in CandidateStoreRun;rewrite PoView in OriginalStoreRun.
  cbn [bind_execution] in CandidateStoreRun,OriginalStoreRun.
  rewrite Arguments in CandidateStoreRun.
  destruct (lookup_scalars Po (shape_store_indices shape)) as [arguments| | | |] eqn:StoreArguments;
    cbn [bind_execution] in CandidateStoreRun,OriginalStoreRun;
    [|destruct (lookup_binding Po (shape_fold_result shape));discriminate..].
  destruct (lookup_binding Pc (shape_fold_result shape)) as [candidate_value| | | |] eqn:CandidateLookup;
    cbn [bind_execution] in CandidateStoreRun;try discriminate.
  destruct (eval_runtime_memref_store iw cfg (execution_access_context context) candidate_memory
    (FloatingMemrefBinding Binary32 out_view) arguments candidate_value) as [stored_candidate| | | |] eqn:CandidateWrite;
    cbn [bind_execution] in CandidateStoreRun;try discriminate.
  injection CandidateStoreRun as _ <-.
  destruct (fp32_store_effect _ _ _ _ _ _ _ _ CandidateWrite)
    as [w [offset [candidate_allocation [CandidateWord [WordValid [Resolved [Aligned [CandidatePresent CandidateWritten]]]]]]]].
  apply lookup_binding_some in CandidateLookup;rewrite PcValue,CandidateWord in CandidateLookup.
  injection CandidateLookup as JoinWord;fold (fp32_binding w) in JoinWord.
  rewrite (join_bind_ext _ _ _ Values) in JoinWord.
  destruct (reassociated_bindings_budget L blocks tiles (length (candidate_lanes candidate)) tree w Blocks Tiles Cover LaneCount
    Leaves TermsBudget JoinWord) as [r [Chain Budget]].
  rewrite <- TermsConcat in Chain,Budget.
  rewrite Chain in PoValue.
  unfold lookup_binding in OriginalStoreRun;rewrite PoValue in OriginalStoreRun;unfold fp32_binding in OriginalStoreRun;
  cbn [bind_execution] in OriginalStoreRun.
  destruct (eval_runtime_memref_store iw cfg (execution_access_context context) original_memory
    (FloatingMemrefBinding Binary32 out_view) arguments (FloatingBinding (FloatBits Binary32 r))) as [stored_original| | | |] eqn:OriginalWrite;
    cbn [bind_execution] in OriginalStoreRun;try discriminate.
  injection OriginalStoreRun as _ <-.
  destruct (fp32_store_effect _ _ _ _ _ _ _ _ OriginalWrite)
    as [r' [offset' [original_allocation [OriginalWord [ReferenceValid [Resolved' [_ [OriginalPresent OriginalWritten]]]]]]]].
  injection OriginalWord as <-.
  rewrite Resolved in Resolved';injection Resolved' as <-.
  rewrite StoreAllocation in CandidatePresent,CandidateWritten,OriginalPresent,OriginalWritten.
  (* the observer *)
  set (slot:={|output_format:=Binary32;output_allocation:=excluded;output_offset:=offset|}).
  set (observation:={|observed_slot:=slot;observed_terms:=terms|}).
  exists observation;split.
  { unfold fma_observe_row;rewrite OriginalBind;cbn [bind_execution].
    rewrite ObservedSetup;cbn [bind_execution].
    rewrite InitialFold;cbn [bind_execution].
    destruct (bind_one_swap _ _ _ fma_zero_binding _ FoldBind) as [folded [Folded FoldedAgree]].
    rewrite Folded;cbn [bind_execution].
    destruct (scoped_prefix_execution (shape_row_post shape) (shape_row_post shape) ofuel (post_scope base shape) (fun id=>id)
      iw cfg context Fo folded initial post_rest Po initial Context (identity_injective _)
      ltac:(intros id [_ Other];symmetry;apply FoldedAgree,Other) PostScoped ObservedPost) as [after [ObservedPostRun Related]].
    rewrite ObservedPostRun;cbn [bind_execution].
    assert (RelatedAgree:forall id,post_scope base shape id -> Po id=after id) by exact Related.
    unfold fma_store_slot;rewrite <- (RelatedAgree _ ViewScope),PoView.
    rewrite <- (lookup_scalars_agree _ _ _ _ IndexScopes RelatedAgree),StoreArguments;cbn [bind_execution].
    rewrite Resolved;cbn [bind_execution].
    rewrite StoreAllocation;reflexivity. }
  assert (SlotFacts:fp32_output_slot excluded slot) by (split;[reflexivity|];split;[reflexivity|exact Aligned]).
  split;[eapply memories_agree_except_trans;[apply memories_agree_except_sym;rewrite OriginalWritten;apply floating_write_agrees|exact OriginalInitial]|].
  split;[eapply memories_agree_except_trans;[apply memories_agree_except_sym;rewrite CandidateWritten;apply floating_write_agrees|exact CandidateInitial]|].
  split;[apply Forall_app;split;[exact Slots|constructor;[exact SlotFacts|constructor]]|].
  rewrite OriginalWritten,CandidateWritten.
  apply numerical_observation_same_slots with (first:=slot::map observed_slot observations).
  { intros other;rewrite map_app,in_app_iff;cbn;tauto. }
  apply (numerical_overwrite_extend _ _ (latest_budget fma_observation_limit observations)).
  - exact Numerical.
  - exact OriginalPresent.
  - exact CandidatePresent.
  - intros other Inside;apply in_map_iff in Inside as [found [<- Found]].
    rewrite Forall_forall in Slots;destruct (Slots found Found) as [Format [_ OtherAligned]].
    destruct (fp32_slots_equal_or_disjoint slot (observed_slot found) eq_refl Format Aligned OtherAligned) as [Same|Disjoint];
      [left;symmetry;exact Same|right;exact Disjoint].
  - intros other _ Other;unfold latest_budget;rewrite find_observation_app_other;[reflexivity|exact (fun E=>Other (eq_sym E))].
  - unfold latest_budget;rewrite find_observation_app_match by reflexivity;exact Budget.
Qed.
End Row.
