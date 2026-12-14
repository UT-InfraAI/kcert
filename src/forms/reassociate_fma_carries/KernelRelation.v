(** * The kernel certificate provides the kernel relation of the refinement.
    Every hypothesis of the kernel simulation is a checked fact of the
    certificate; the input views, the output view and its allocation come
    from the caller contract (typing, caller views and separations). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar FloatingBits ExecutionOutcome RuntimeBinding RuntimeTypes StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import ByteMemory Memref FiniteMemory KernelArguments LaunchContext NormalizedInvocation SerialInvocation Invocation.
From Kcert.Spec.contract Require Import SourceGuarantee.
From Kcert.Spec.problem Require Import InputContract BaselineSource.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.execution Require Import IterationFootprints RuntimeResultReadFrames.
From Kcert.Framework Require Import SourceFamily SourceLaunch SourceApi SourceNumericalPolicy.
From Kcert.Forms.reassociate_fma_carries Require Import Syntax CandidateSyntax Observer Context Initialization ScopedPrefix MemoryTransport
  ConstantPrefix Chains LaneRun BindingBudget Provenance Nf4Provenance RowSimulation KernelSimulation KernelChecks TileCertificate KernelCertificate CallerProjection FmaRefinement.
Import ListNotations.
Open Scope Z_scope.

Lemma attached_parameter_binding : forall params values arguments,
  attach_arguments params values=Returned arguments -> NoDup (map fst params) ->
  forall position id ty,nth_error params position=Some (id,ty) ->
  exists value,nth_error values position=Some value /\ argument_environment arguments id=Some value.
Proof.
  induction params as [|[head ty0] rest IH];intros values arguments Attach Distinct position id ty Nth;
    [destruct position;discriminate|].
  destruct values as [|value later];cbn in Attach;[discriminate|].
  destruct (attach_arguments rest later) as [tail| | | |] eqn:Tail;cbn [bind_execution] in Attach;try discriminate.
  injection Attach as <-.
  inversion Distinct as [|? ? Absent Rest];subst.
  destruct position as [|position];cbn in Nth|-*.
  - injection Nth as <- <-;exists value;split;[reflexivity|].
    unfold argument_environment;cbn;rewrite Nat.eqb_refl;reflexivity.
  - destruct (IH later tail Tail Rest position id ty Nth) as [found [Found Lookup]].
    exists found;split;[exact Found|].
    unfold argument_environment in *;cbn.
    destruct (Nat.eqb id head) eqn:Same;[|exact Lookup].
    apply Nat.eqb_eq in Same;subst;exfalso;apply Absent.
    apply nth_error_In in Nth;apply in_map_iff;exists (head,ty);split;[reflexivity|exact Nth].
Qed.
Lemma typed_parameter_binding : forall iw types values position ty value,
  runtime_arguments_valid iw types values -> nth_error types position=Some ty -> nth_error values position=Some value ->
  runtime_binding_check iw ty value=true.
Proof.
  intros iw types values position ty value Valid;revert position;unfold runtime_arguments_valid in Valid.
  induction Valid as [|ty' value' types' values' Head Tail IH];intros [|position] Typed Found;cbn in Typed,Found;try discriminate.
  - congruence.
  - exact (IH position Typed Found).
Qed.
Lemma forallb_app_split : forall {A} (f:A->bool) first second,
  forallb f (first++second)=true -> forallb f first=true /\ forallb f second=true.
Proof. intros;rewrite forallb_app in H;apply Bool.andb_true_iff in H;exact H. Qed.
Lemma forallb_member : forall {A} (f:A->bool) items item,forallb f items=true -> In item items -> f item=true.
Proof. intros A f items item All Inside;rewrite forallb_forall in All;exact (All item Inside). Qed.
Lemma option_z_is_sound : forall value expected,option_z_is value expected=true -> value=Some expected.
Proof. intros [actual|] expected E;cbn in E;[apply Z.eqb_eq in E;subst;reflexivity|discriminate]. Qed.

Lemma store_parameter_sound : forall params shape out,fma_store_parameterb params shape out=true ->
  exists constraints,nth_error params out=Some (shape_store_view shape,FloatingMemrefType Binary32 constraints).
Proof.
  intros params shape out Store;unfold fma_store_parameterb in Store.
  destruct (nth_error params out) as [[id [scalar|constraints|format|f constraints]]|];try discriminate;destruct f;try discriminate.
  apply Nat.eqb_eq in Store;subst;exists constraints;reflexivity.
Qed.

Section Relation.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable policy:bound_source_numerical_policy target (session_original _ session) (session_selector _ session)
  (session_schema _ session) (session_admission _ session).
Variable initialized:compiled_fma_initialization target session bound policy.
Let shape:=fma_initialized_shape initialized.
Let before_kernel:=serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ (session_admission _ session)).
Variable next:normalized_module.
Variable after:checked_serial_source target next (session_selector _ session) (session_schema _ session).
Let after_kernel:=serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ after).
Variable candidate:fma_candidate_shape.
Variable captures:nat.
Hypothesis Described:describe_fma_candidate shape captures (decoded_body (decoded_function_region after_kernel))=Some candidate.
Variable certificate:fma_kernel_static (source_contract_index target) (decoded_function_parameters before_kernel)
  (fma_initialized_premises initialized) (contract_separations (session_schema _ session)) shape candidate.

Theorem certified_kernel_relation : fma_kernel_relation target session bound policy initialized next after.
Proof.
  intros values entries arguments original_final candidate_final candidate_fuel Contract Globals PremiseValid Attached OriginalRun CandidateRun.
  destruct certificate as [tile base out positions tree blocks tiles subs views_field inner_field TreeDescribed Fulls Provenance SetupScoped PostScoped
    BlockScoped TermScoped OuterScoped Transport ViewsScopedb ShapeIdsb StoreIdsb HeaderIdsb PostKeepsb Freshb SetupAvoidsb
    ExtraReadonly ExtraFreshb UnboundFreshb UnboundRootb Constants Rangesb Store Positions Distinct].
  destruct tile as [block_support term_support Block Term original_inner lane_bound lane_all Static inner_ids [InnerListed OriginalInnerListed]
    OriginalInnerDistinct TileBound CarryBound AllBound Results TileFree CarryFree TileDistinct IndexCarry OffsetsOut WidthOut
    ThirtyTwoOut UpperOut].
  cbn [ks_views ks_inner tile_inner_ids] in *.
  set (views:=map (fma_parameter_id (decoded_function_parameters before_kernel)) positions) in *.
  (* bodies and context *)
  pose proof (describe_fma_source_sound _ _ (fma_initialized_described initialized)) as SourceBody.
  unfold fma_session_body in SourceBody;rewrite SourceBody in OriginalRun.
  pose proof (describe_fma_candidate_sound _ _ _ _ Described) as CandidateBody;unfold after_kernel in CandidateBody;
  rewrite CandidateBody in CandidateRun.
  destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ (session_admission _ session)))
    as [_ [_ [_ [_ [_ [_ [_ [_ [Launch _]]]]]]]]].
  pose proof (serial_execution_context_checked _ Launch) as Context.
  destruct Contract as [Typing [_ [_ [Callers [_ [_ Separations]]]]]].
  (* the output view *)
  destruct (store_parameter_sound _ _ _ Store) as [constraints OutParameter].
  destruct (attached_parameter_binding (decoded_function_parameters before_kernel) values arguments Attached Distinct out _ _ OutParameter)
    as [out_value [OutValue OutBinding]].
  pose proof (typed_parameter_binding _ _ _ out _ _ Typing (map_nth_error snd _ _ OutParameter) OutValue) as OutTyped.
  destruct out_value as [|out_view'|[|]|out_format out_view];cbn in OutTyped;try discriminate.
  destruct out_format;try discriminate.
  set (excluded:=view_allocation out_view).
  (* readonly input views *)
  assert (Avoid:views_avoid excluded views (argument_environment arguments)).
  { intros id Inside;unfold views in Inside;apply in_map_iff in Inside as [position [<- Position]].
    pose proof (forallb_member _ _ _ Positions Position) as Separated.
    unfold fma_separated_position in Separated;apply Bool.andb_true_iff in Separated as [Range Pair].
    apply Nat.ltb_lt in Range;apply existsb_exists in Pair as [[first second] [PairIn PairEq]].
    cbn in PairEq;apply Bool.andb_true_iff in PairEq as [First Second];apply Nat.eqb_eq in First,Second;subst first second.
    destruct (nth_error (decoded_function_parameters before_kernel) position) as [[id ty]|] eqn:Nth;[|apply nth_error_None in Nth;exfalso;apply (Nat.lt_irrefl position);eapply Nat.lt_le_trans;[exact Range|exact Nth]].
    assert (Id:fma_parameter_id (decoded_function_parameters before_kernel) position=id).
    { unfold fma_parameter_id;rewrite (nth_error_nth _ _ _ Nth);reflexivity. }
    rewrite Id.
    destruct (attached_parameter_binding (decoded_function_parameters before_kernel) values arguments Attached Distinct position _ _ Nth) as [value [Value Binding]].
    exists value;split;[exact Binding|].
    rewrite Forall_forall in Separations;destruct (Separations _ PairIn) as [left [right [Left [Right Different]]]].
    cbn [fst snd input_values serial_input] in Left,Right;unfold argument_view in Left,Right;rewrite OutValue in Right;injection Right as <-.
    intros view View;rewrite Value in Left.
    destruct value;cbn in View,Left;try discriminate;injection View as <-;injection Left as <-;unfold excluded;exact Different. }
  (* the caller lists the output allocation *)
  assert (Listed:caller_listedb (serial_input values entries) excluded=true).
  { rewrite Forall_forall in Callers;pose proof (Callers _ (nth_error_In _ _ OutValue)) as [_ [_ [allocation [Present _]]]].
    exact (lookup_allocation_listed _ _ _ Present). }
  (* static facts *)
  apply forallb_app_split in Transport as [SetupChecked Transport].
  apply forallb_app_split in Transport as [PostChecked Transport].
  apply forallb_app_split in Transport as [ObservedChecked Transport].
  apply forallb_app_split in Transport as [PrefixChecked OuterChecked].
  assert (ViewsScoped:forall id,In id views -> post_scope base shape id).
  { pose proof (post_ids_sound _ _ _ ViewsScopedb) as All;rewrite Forall_forall in All;exact All. }
  assert (FreshResults:forall id,In id (candidate_fulls candidate++runtime_prefix_result_ids (candidate_tree candidate)) ->
    id=shape_fold_result shape \/ ~(id<base)%nat).
  { intros id Inside;pose proof (forallb_member _ _ _ Freshb Inside) as Check;apply Bool.orb_true_iff in Check as [Same|Fresh].
    - left;apply Nat.eqb_eq,Same.
    - right;apply Bool.negb_true_iff,Nat.ltb_ge in Fresh;lia. }
  assert (SetupAvoids:forall id,In id (runtime_prefix_result_ids (shape_row_setup shape)) ->
    ~In id original_inner /\ id<>loop_induction (shape_fold shape) /\ id<>shape_fold_carry shape /\
    forall prior j lane rest (Split:candidate_lane_list candidate=prior++(j,lane)::rest),
      ~In id (static_inner _ _ _ _ _ (Static prior j lane rest Split))).
  { intros id Inside;pose proof (forallb_member _ _ _ SetupAvoidsb Inside) as Check.
    apply Bool.andb_true_iff in Check as [Check NotCarry];apply Bool.andb_true_iff in Check as [NotInner NotIndex].
    apply Bool.negb_true_iff in NotInner,NotIndex,NotCarry;apply memberb_false in NotInner;apply Nat.eqb_neq in NotIndex,NotCarry.
    split;[intros I;exact (NotInner (OriginalInnerListed id I))|].
    split;[exact NotIndex|];split;[exact NotCarry|].
    intros prior j lane rest Split I;exact (NotInner (InnerListed prior j lane rest Split id I)). }
  assert (ExtraFresh:forall id,In id (runtime_prefix_result_ids (candidate_extra candidate)) -> ~(id<base)%nat).
  { intros id Inside;pose proof (forallb_member _ _ _ ExtraFreshb Inside) as Check.
    apply Bool.negb_true_iff,Nat.ltb_ge in Check;lia. }
  assert (UnboundFresh:forall id,In id (kernel_unbound shape inner_ids) ->
    id<>loop_induction (shape_outer shape) /\ id<>loop_induction (shape_row shape) /\
    ~In id (runtime_prefix_result_ids (shape_outer_setup shape))).
  { intros id Inside;pose proof (forallb_member _ _ _ UnboundFreshb Inside) as Check.
    apply Bool.andb_true_iff in Check as [Check NotSetup];apply Bool.andb_true_iff in Check as [NotOuter NotRow].
    apply Bool.negb_true_iff in NotOuter,NotRow,NotSetup;apply Nat.eqb_neq in NotOuter,NotRow.
    exact (conj NotOuter (conj NotRow (memberb_false _ _ NotSetup))). }
  assert (Ranges:row_ranges (source_contract_index target) candidate blocks tiles subs).
  { unfold fma_rangesb,fma_lanes in Rangesb;repeat rewrite Bool.andb_true_iff in Rangesb.
    destruct Rangesb as [[[[[[[[B T] C] W] BH] TH] S0] SH] L].
    apply Z.ltb_lt in B,W,BH,TH,SH;apply Z.leb_le in T,C,S0;apply Nat.leb_le in L.
    constructor;try assumption;lia. }
  assert (TermsBudgetOk:forall root_fuel r0 root_env m0 setup terms,
    eval_instruction_prefix root_fuel (source_contract_index target) (source_contract_memory target) (fma_serial_context target)
      (shape_prefix shape) (argument_environment arguments) (listed_memory entries)=Returned (r0,(root_env,m0)) ->
    existing_bindings_preserved root_env setup ->
    fma_observe_fold (source_contract_index target) (source_contract_memory target) (fma_serial_context target)
      (fma_source_fuel target session) shape setup (listed_memory entries)=Returned terms ->
    length terms=(Z.to_nat blocks*(Z.to_nat subs*length (shape_term_fmas shape)))%nat ->
    fma_terms_budget_ok terms).
  { intros root_fuel r0 root_env m0 setup terms RootRun Pres FoldRun Len.
    unfold fma_provenance_budgetb in Provenance;apply Bool.orb_true_iff in Provenance as [Bonsai|Nf4].
    - apply Bool.andb_true_iff in Bonsai as [Prov Count];apply Nat.leb_le in Count.
      left;split;[|lia].
      intros x0 y0 Inside a0 c0 -> ->.
      unfold fma_observe_fold in FoldRun.
      destruct (fma_loop_bounds _ _ _) as [[[lo hi] st]| | | |];cbn [bind_execution] in FoldRun;try discriminate.
      destruct (fma_collect_in _ _ _ _ _ _ _ FoldRun Inside) as [b [part [BlockObs InPart]]].
      exact (observed_block_provenance _ _ _ _ _ _ _ _ _ Prov BlockObs _ _ InPart a0 c0 eq_refl eq_refl).
    - destruct (nf4_provenanceb (decoded_function_parameters before_kernel) (fma_initialized_premises initialized) shape)
        as [[Bs Bx]|] eqn:Nf4Check;[|discriminate].
      apply Bool.andb_true_iff in Nf4 as [Len65 Norm420];apply Z.leb_le in Len65,Norm420.
      right;exists (2^(Bs+Bx+298));split;[apply Z.pow_nonneg;lia|split;[|split]].
      + intros x0 y0 Inside a0 c0 -> ->.
        unfold fma_observe_fold in FoldRun.
        destruct (fma_loop_bounds _ _ _) as [[[lo hi] st]| | | |];cbn [bind_execution] in FoldRun;try discriminate.
        destruct (fma_collect_in _ _ _ _ _ _ _ FoldRun Inside) as [b [part [BlockObs InPart]]].
        destruct (observed_block_nf4_provenance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          Nf4Check (block_readonly _ _ Block) (term_readonly _ _ Term) Attached Distinct PremiseValid RootRun Pres BlockObs)
          as [_ [_ [_ Bound]]].
        exact (Bound _ _ InPart a0 c0 eq_refl eq_refl).
      + rewrite Len;exact Len65.
      + rewrite Len;exact Norm420. }
  assert (RootFacts:forall fuel rest local final,
    eval_instruction_prefix fuel (source_contract_index target) (source_contract_memory target) (fma_serial_context target)
      (shape_prefix shape++candidate_extra candidate) (argument_environment arguments) (listed_memory entries)=Returned (rest,(local,final)) ->
    root_constants shape candidate local blocks tiles subs /\ forall id,In id (kernel_unbound shape inner_ids) -> local id=None).
  { intros fuel rest local final Root;split.
    - unfold fma_constantsb in Constants;repeat rewrite Bool.andb_true_iff in Constants.
      destruct Constants as [[[[[[[[[[Lower Upper] Step] SubLower] SubUpper] SubStep] Initial] Tiles] Width] ThirtyTwo] Offsets].
      assert (Index:forall id c,option_z_is (fma_index_constant (fma_roots shape candidate) id) c=true -> local id=Some (ScalarBinding (Bits Index c))).
      { intros id c Check;apply option_z_is_sound in Check.
        exact (proj2 (prefix_fma_index_constant _ _ _ _ _ _ _ _ _ _ _ _ Root Check)). }
      constructor;try (apply Index;assumption).
      + apply option_z_is_sound in Initial;exact (proj2 (prefix_fma_f32_constant _ _ _ _ _ _ _ _ _ _ _ _ Root Initial)).
      + intros j lane Inside;exact (Index _ _ (forallb_member _ _ _ Offsets Inside)).
    - intros id Inside;destruct (local id) as [binding|] eqn:Bound;[exfalso|reflexivity].
      pose proof (forallb_member _ _ _ UnboundRootb Inside) as Check.
      apply Bool.andb_true_iff in Check as [NotParameter NotResult];apply Bool.negb_true_iff in NotParameter,NotResult.
      destruct (prefix_domain _ _ _ _ _ _ _ _ _ _ id Root ltac:(rewrite Bound;discriminate)) as [InParameters|Result].
      + apply argument_environment_domain in InParameters.
        destruct (attach_arguments_exact _ _ _ Attached) as [Signature _].
        assert (Listed':In id (map fst (argument_signature arguments))).
        { unfold argument_signature,argument_ids in *;rewrite map_map;exact InParameters. }
        rewrite Signature in Listed';exact (memberb_false _ _ NotParameter Listed').
      + exact (memberb_false _ _ NotResult Result). }
  destruct (kernel_step (source_contract_index target) (source_contract_memory target) (fma_serial_context target) Context shape candidate
    base excluded views block_support term_support original_inner lane_bound lane_all Block Term Static tree TreeDescribed Fulls
    SetupScoped PostScoped BlockScoped TermScoped SetupChecked PostChecked ObservedChecked ViewsScoped
    (below_ids_sound _ _ ShapeIdsb) (post_ids_sound _ _ _ StoreIdsb) (memberb_false _ _ PostKeepsb) FreshResults SetupAvoids
    TileBound CarryBound AllBound Results TileFree CarryFree TileDistinct IndexCarry OffsetsOut WidthOut ThirtyTwoOut UpperOut
    PrefixChecked ExtraReadonly ExtraFresh OuterScoped OuterChecked (below_ids_sound _ _ HeaderIdsb) inner_ids InnerListed
    OriginalInnerListed OriginalInnerDistinct UnboundFresh (argument_environment arguments) (listed_memory entries)
    (fma_source_fuel target session) candidate_fuel (fma_source_fuel target session) (Nat.max (fma_source_fuel target session) candidate_fuel)
    [] original_final [] candidate_final out_view blocks tiles subs Avoid OutBinding eq_refl Ranges TermsBudgetOk RootFacts
    ltac:(lia) ltac:(lia) ltac:(lia) OriginalRun CandidateRun) as [observations [Observed Related]].
  exists excluded,observations;split;[exact Observed|split;[exact Related|exact Listed]].
Qed.
End Relation.
