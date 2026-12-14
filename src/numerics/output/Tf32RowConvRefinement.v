(** * The row-run TF32 convolution kernel refines the source under value premises (#470).
    [source_api_tf32_row_conv_refinement] is [Tf32ConvPremisedRefinement.source_api_tf32_conv_premised_refinement]
    for the plan of the row-run class (emit/Tf32RowConvPrinter.v): the machine, the source chain, the budget and the
    guard-free run are those of the generalized convolution; only the tiles differ ([tr_geometry], which is a valid
    geometry of every valid shape). The plan is selected only when the value premises discharge the guard, so the
    guard holds on every tile and the guard-free machine ([Tf32ConvUnguarded]) has the guarded machine's guarantees.

    The device premises [a100_mma_tf32_numerical_conformance] and [mma_tf32_native_responds] are hypotheses, never
    axioms. The result is "correct for callers in R", where R is the stated premises. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR RuntimeStructured NormalizedDeclarations NormalizedStructured ExecutionOutcome StaticTypes RuntimeTypes.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory KernelArguments Memref MemoryEquivalence I32Subgroup LaunchContext SerialInvocation.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.SourceAdmission base.NativeArgumentSeparation execution.IterationControl
 memory.NativeIndexBounds execution.StructuredEquality integer.SubgroupNativeOrigin integer.SubgroupCallerViews
 integer.I32SubgroupMemory.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized WarpFoldLaunch WarpFoldKernelBytes.
From Kcert.Analyses.tf32mma Require Import Tf32MmaChain Tf32MmaOutput Tf32SourceTemplate Tf32SourceIteration Tf32SourceValues Tf32MmaRecipe.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvFacts Tf32ConvShape Tf32ConvWindow Tf32ConvEvent Tf32ConvKernel Tf32ConvValues Tf32ConvRecipe Tf32ConvOutput Tf32ConvRuns.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics Tf32ConvNumerics.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
From Kcert.Emit Require Import Tf32ConvPlan ContractBoundsPrinter SubgroupNativeAdmission.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi SourceSubgroupAdmission SourceWarpFoldAdmission.
Import ListNotations.
From Kcert.Spec.machine Require Import Tf32ConvUnguarded.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Analyses.tf32conv Require Import Tf32ConvDischarge.
From Kcert.Analyses.plans Require Import Tf32RowConvPlan.
From Kcert.Numerics.output Require Import Tf32ConvNativeRefinement Tf32ConvPremisedRefinement.
From Kcert.Spec.machine Require Import Tf32ConvPacked.
From Kcert.Analyses.tf32conv Require Import Tf32ConvPackedRuns.
From Kcert.Analyses.numerics Require Import Tf32ConvPackedNumerics.
Import ListNotations.

From Kcert.Analyses.tf32conv Require Import Tf32ConvShape.
From Stdlib Require Import Lia.
Import ListNotations.

(** ** The tiles of the class are a valid geometry of every valid shape. *)
Lemma tr_vec_positive : forall s,(0<tr_vec s)%nat.
Proof. intros s;unfold tr_vec;repeat destruct (Nat.eqb _ _);lia. Qed.
Definition tr_candidate_ok s (c:nat*nat*nat) :=
  (0<snd (fst c))%nat /\ (snd (fst c)<=128)%nat /\ snd c=Nat.min (128/snd (fst c)) (tg_out_h s).
Lemma tr_candidate_shape : forall s cols,(0<cols)%nat -> (cols<=128)%nat -> tr_candidate_ok s (tr_candidate s cols).
Proof. intros s cols C0 C1;unfold tr_candidate_ok,tr_candidate;cbn;split;[exact C0|split;[exact C1|reflexivity]]. Qed.
Lemma tr_pick_ok : forall s best k,tr_candidate_ok s best -> (0<k)%nat -> (k<=tr_high s/tr_vec s)%nat ->
  tr_candidate_ok s (tr_pick s best k).
Proof.
  intros s best k Best K KB;unfold tr_pick.
  pose proof (tr_vec_positive s) as V.
  destruct (Nat.ltb _ _);[exact Best|].
  destruct (Nat.leb _ _);[|exact Best].
  apply tr_candidate_shape;[nia|].
  assert (H:(tr_vec s*k<=tr_vec s*(tr_high s/tr_vec s))%nat) by (apply Nat.mul_le_mono_l;exact KB).
  pose proof (Nat.Div0.mul_div_le (tr_high s) (tr_vec s)) as D.
  unfold tr_high in *;lia.
Qed.
Lemma tr_fold_ok : forall s ks best,tr_candidate_ok s best -> (forall k,In k ks -> 0<k /\ k<=tr_high s/tr_vec s)%nat ->
  tr_candidate_ok s (fold_left (tr_pick s) ks best).
Proof.
  intros s ks;induction ks as [|k rest IH];intros best Best Range;cbn;[exact Best|].
  apply IH;[|intros k' In';apply Range;right;exact In'].
  destruct (Range k (or_introl eq_refl)) as [K0 K1];apply tr_pick_ok;assumption.
Qed.
Theorem tr_geometry_valid : forall s,tg_shape_validb s=true -> tg_geometry_validb s (tr_geometry s)=true.
Proof.
  intros s Valid;pose proof (tg_shape_validb_facts s Valid) as Shape.
  destruct (tg_out_positive s Shape) as [_ [OH OW]].
  pose proof (tr_vec_positive s) as V.
  assert (Span:(0<tr_span s)%nat).
  { unfold tr_span,tg_ceil;apply Nat.mul_pos_pos;[|exact V].
    apply Nat.div_str_pos;lia. }
  assert (Start:tr_candidate_ok s (tr_candidate s (tr_high s))) by (apply tr_candidate_shape;unfold tr_high;lia).
  assert (Ok:tr_candidate_ok s (tr_choice s)).
  { unfold tr_choice;apply tr_fold_ok;[exact Start|].
    intros k Member;apply in_seq in Member;lia. }
  unfold tr_geometry;destruct (tr_choice s) as [[tiles cols] trows] eqn:Choice.
  destruct Ok as [C0 [C1 T]];cbn in C0,C1,T.
  assert (Q:(0<128/cols)%nat) by (apply Nat.div_str_pos;lia).
  assert (TP:(0<trows)%nat) by (rewrite T;apply Nat.min_glb_lt;assumption).
  assert (Fit:(cols*trows<=128)%nat).
  { rewrite T;apply Nat.le_trans with (cols*(128/cols))%nat;[apply Nat.mul_le_mono_l,Nat.le_min_l|].
    apply Nat.Div0.mul_div_le. }
  unfold tg_geometry_validb;cbn [tg_mblock tg_slots tg_cols tg_trows].
  unfold tr_mblock;destruct (Nat.eqb (tg_out_channels s) 64);
  repeat rewrite Bool.andb_true_iff;repeat split;try reflexivity;
    first [apply Nat.ltb_lt;assumption|apply Nat.leb_le;assumption].
Qed.

Lemma tr_selected_geometry_valid : forall function s,tg_shape_validb s=true ->
  tg_geometry_validb s (tr_selected_geometry function s)=true.
Proof.
  intros function s Valid;unfold tr_selected_geometry.
  destruct (tr_small_packedb function s);[|apply tr_geometry_valid;exact Valid].
  unfold tg_geometry_validb,tr_mblock;destruct (Nat.eqb (tg_out_channels s) 64);reflexivity.
Qed.

Lemma tr_native_plan_discharge : forall premises origin bits flags sites function plan,
  tr_native_plan_of premises origin bits flags sites function=Some plan -> tg_premises_dischargeb premises function=true.
Proof.
  intros premises origin bits flags sites function plan Selected;unfold tr_native_plan_of in Selected.
  destruct (tg_premises_dischargeb premises function);[reflexivity|discriminate].
Qed.
Lemma tr_native_plan_guard_free : forall premises origin bits flags sites function plan,
  tr_native_plan_of premises origin bits flags sites function=Some plan -> tgp_guard_free plan=true.
Proof.
  intros premises origin bits flags sites function plan Selected;unfold tr_native_plan_of in Selected.
  destruct (tg_premises_dischargeb premises function);[|discriminate].
  destruct origin as [original|];[|discriminate].
  destruct (Z.eqb bits 64);[|discriminate].
  destruct (tg_check_recipe function) as [recipe|];[|discriminate].
  destruct (_ && _ && _);[|discriminate].
  destruct (wf_launch_dimensions function) as [[block grid]|];[|discriminate].
  destruct (tc_parameter_extent function (tgr_input_position recipe));[|discriminate].
  destruct (tc_parameter_extent function (tgr_weight_position recipe));[|discriminate].
  destruct (tc_parameter_extent function (tgr_output_position recipe));[|discriminate].
  destruct (if tg_bias (tgr_shape recipe) then _ else _);[|discriminate].
  destruct (_ && _ && _);[|discriminate].
  injection Selected as <-;reflexivity.
Qed.

Theorem tr_native_plan_requires_recipe : forall premises origin bits flags sites function plan,
  tr_native_plan_of premises origin bits flags sites function=Some plan ->
  exists original recipe,origin=Some original /\ bits=64%Z /\ tg_check_recipe function=Some recipe /\
  tg_origin_matchesb original recipe=true /\ nth (tgr_output_position recipe) flags false=true /\
  tgp_shape plan=tgr_shape recipe /\ tgp_geometry plan=tr_selected_geometry function (tgr_shape recipe) /\
  exists block grid input_extent weight_extent output_extent bias_extent,
  wf_launch_dimensions function=Some (block,grid) /\ block=Z.of_nat tg_threads /\ (0<grid)%Z /\
  tgp_grid plan=Z.to_nat grid /\
  tc_parameter_extent function (tgr_input_position recipe)=Some input_extent /\
  tc_parameter_extent function (tgr_weight_position recipe)=Some weight_extent /\
  tc_parameter_extent function (tgr_output_position recipe)=Some output_extent /\
  (if tg_bias (tgr_shape recipe) then tc_parameter_extent function (tgr_bias_position recipe) else Some 0%Z)=Some bias_extent /\
  existsb (tg_bound_siteb recipe input_extent weight_extent output_extent bias_extent) sites=true.
Proof.
  intros premises origin bits flags sites function plan Selected;unfold tr_native_plan_of in Selected.
  destruct (tg_premises_dischargeb premises function);[|discriminate].
  destruct origin as [original|];[|discriminate].
  destruct (Z.eqb_spec bits 64) as [Bits|];[|discriminate].
  destruct (tg_check_recipe function) as [recipe|] eqn:Recipe;[|discriminate].
  destruct ((if tr_packed_requestedb function then tr_classb _ else tr_legacy_classb _) &&
    tg_origin_matchesb original recipe && _) eqn:Origin;[|discriminate].
  apply Bool.andb_true_iff in Origin as [Origin Flag].
  apply Bool.andb_true_iff in Origin as [_ Origin].
  destruct (wf_launch_dimensions function) as [[block grid]|] eqn:Dims;[|discriminate].
  destruct (tc_parameter_extent function (tgr_input_position recipe)) as [ie|] eqn:Ie;[|discriminate].
  destruct (tc_parameter_extent function (tgr_weight_position recipe)) as [we|] eqn:We;[|discriminate].
  destruct (tc_parameter_extent function (tgr_output_position recipe)) as [oe|] eqn:Oe;[|discriminate].
  destruct (if tg_bias (tgr_shape recipe) then _ else _) as [be|] eqn:Be;[|discriminate].
  destruct (_ && _ && _) eqn:Gate;[|discriminate].
  repeat rewrite Bool.andb_true_iff in Gate;destruct Gate as [[Block Grid] Site].
  injection Selected as <-.
  exists original,recipe;repeat split;try assumption;try reflexivity.
  exists block,grid,ie,we,oe,be;repeat split;try assumption;try reflexivity.
  - apply Z.eqb_eq;exact Block.
  - apply Z.ltb_lt;exact Grid.
Qed.

(** The A100 instances below are checked by conversion against the profile theorems; the
    budget recursion is compared by its arguments, never unfolded (#561). *)
Local Strategy opaque [Kcert.Spec.ir.AccumulationBudget.accumulation_error_budget].
Lemma tr_conv_refinement_views_at : forall params,tc_profile_admissible params -> forall target (session:source_session target) premises bits sites source function plan
  values entries native,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  let original:=source_api_native_origin target session in
  tr_native_plan_of premises (Some original) bits
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  let s:=tgp_shape plan in let g:=tgp_geometry plan in let grid:=tgp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists recipe rows output_view xview wview bview allocation final,
  source_contract_index target=Index64 /\ tg_check_recipe function=Some recipe /\
  argument_view values (tgr_input_position recipe)=Some xview /\
  argument_view values (tgr_weight_position recipe)=Some wview /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (tg_value_payload s cfg context memory xview wview bview) (seq 0 (rows*tg_out_plane s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  let e:=tc_view_words cfg context memory bview in
  (exists actions state,tg_run native s g rows grid w x e actions tg_initial state /\ tg_finished s g rows grid state) /\
  (forall actions state,tg_run native s g rows grid w x e actions tg_initial state ->
    (forall action next,~tg_step native s g rows grid w x e action state next) ->
    tg_finished s g rows grid state /\ tg_outputs_related_at params s cfg context memory xview wview bview rows state).
Proof.
  intros params Admissible target session premises bits sites source function plan values entries native Conforming Responds original Selected BoundPlan
    Input s g grid cfg context memory.
  destruct (tr_native_plan_requires_recipe _ _ _ _ _ _ _ Selected)
    as [actual [recipe [Origin [Bits [Recipe [Matches [Flag [ShapeIs [GeometryIs [block [gridz [input_extent [weight_extent
      [output_extent [bias_extent [Dimensions [Block [GridPositive [GridIs [InputExtent [WeightExtent [OutputExtent [BiasExtent
      Site]]]]]]]]]]]]]]]]]]]]]]].
  injection Origin as <-.
  fold s in ShapeIs;clearbody s;subst s.
  fold g in GeometryIs.
  destruct (tg_check_recipe_sound _ _ Recipe) as [Decoded SourceRecipe].
  destruct (tg_source_recipe_sound _ _ _ _ _ _ _ _ _ SourceRecipe)
    as [Described [Ids [SourceShape [SourceChecked [InputPosition [WeightPosition [OutputPosition [RowsPosition [Views
      [RowsAt BiasPosition]]]]]]]]]].
  set (syntax:=tgr_syntax recipe) in *;set (ids:=tgr_ids recipe) in *;set (s:=tgr_shape recipe) in *;assert (SIs:tgr_shape recipe=s) by reflexivity;clearbody s.
  pose proof (tg_source_checkb_sound _ _ _ SourceChecked) as Facts.
  pose proof (tg_shape_validb_facts _ (tgf_shape _ _ _ Facts)) as Shape.
  assert (GeometryValid:tg_geometry_validb s g=true) by (rewrite GeometryIs;apply tr_selected_geometry_valid;exact (tgf_shape _ _ _ Facts)).
  unfold tg_views_checkb in Views;repeat rewrite Bool.andb_true_iff in Views.
  destruct Views as [[[[InputView WeightView] OutputView] BiasView] ReadViews].
  unfold tg_origin_matchesb in Matches.
  destruct (subgroup_origin_index original) eqn:Index;[discriminate|].
  apply Bool.andb_true_iff in Matches as [SameParameters Body].
  apply (list_equalb_spec _ _ subgroup_origin_parameter_eqb_spec) in SameParameters.
  apply structured_region_equalb_spec in Body.
  unfold wf_describe in Described.
  destruct (wf_parse _) as [parsed|];[|discriminate].
  destruct (structured_region_equalb _ (wf_kernel parsed)) eqn:Kernel_shape;[|discriminate];injection Described as Same;subst parsed.
  apply structured_region_equalb_spec in Kernel_shape.
  change (source_contract_index target=Index64) in Index.
  destruct (source_api_checked_input_contract _ _ _ _ _ Input) as [Contract Globals].
  change (input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (subgroup_origin_parameters original)) (session_schema _ session) values entries) in Contract.
  rewrite Index in Contract.
  destruct (source_api_execute_total _ _ _ _ _ Input) as [final Execute].
  pose proof Execute as Run;unfold source_api_execute in Run;rewrite Input in Run.
  unfold source_api_run in Run;cbn [initial_source_stage stage_checked] in Run.
  destruct (attach_arguments _ values) as [arguments| | | |] eqn:Attached;try discriminate.
  change (attach_arguments (subgroup_origin_parameters original) values=Returned arguments) in Attached.
  destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ (session_admission _ session)))
    as [Attributions [Unique [Integers [Identity [IdsChecked [Types [Program [FunctionCheck [Launch Rest]]]]]]]]].
  assert (ParameterEnvironment:parameter_environment (subgroup_origin_parameters original) values (argument_environment arguments)).
  { eapply attached_parameter_environment;[exact Unique|exact Attached]. }
  assert (ContextChecked:check_execution_context Index64 (source_subgroup_context target)=Returned tt).
  { rewrite <-Index;apply serial_execution_context_checked;exact Launch. }
  change (eval_region_in_context
    (source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ (session_admission _ session))))
    (source_contract_index target) (source_contract_memory target) (source_subgroup_context target) ReturnExit []
    (subgroup_origin_body original) (argument_environment arguments) (listed_memory entries)=Returned ([],final)) in Run.
  remember (source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ (session_admission _ session))))
    as budget eqn:Budget in Run.
  rewrite Index,Body,Kernel_shape in Run.
  rewrite SameParameters in Contract,ParameterEnvironment.
  set (parameters:=decoded_function_parameters (tgr_decoded recipe)) in *.
  (* The caller bound on [rows]. *)
  apply existsb_exists in Site as [[[position identity] upper] [Member SiteChecked]].
  unfold tg_bound_siteb in SiteChecked;repeat rewrite Bool.andb_true_iff in SiteChecked.
  destruct SiteChecked as [[[[[[[[SitePosition SiteIdentity] SitePositive] Covered] SizeBound] InputCovered] WeightCovered]
    BatchCovered] BiasCovered].
  apply Nat.eqb_eq in SitePosition,SiteIdentity;subst position identity.
  unfold tg_sizes_boundb in SizeBound.
  apply Z.ltb_lt in SitePositive,SizeBound;apply Z.leb_le in Covered,InputCovered,WeightCovered,BatchCovered.
  repeat rewrite tc_fast_z_spec in SizeBound;rewrite !tc_fast_z_spec in Covered,InputCovered,WeightCovered,BatchCovered.
  rewrite SIs in SizeBound,Covered,InputCovered,WeightCovered,BatchCovered.
  pose proof (subgroup_bound_plan_upper _ _ _ _ _ _ _ _ BoundPlan Member) as Bound.
  rewrite SameParameters in Bound.
  destruct (native_index_upper_sound _ _ _ _ _ _ _ _ Contract Bound) as [rows [RowsValue [RowsWellFormed [RowsRange UpperRange]]]].
  destruct (ParameterEnvironment _ _ _ RowsAt) as [binding [Binding RowsKnown]].
  rewrite RowsValue in Binding;injection Binding as <-.
  (* Views. *)
  rewrite SameParameters in Flag;apply wf_noalias_mask_selected in Flag.
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment InputView) as [xview [Hx _]].
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment WeightView) as [wview [Hw _]].
  assert (BiasBound:exists bview,tg_bias s=true -> argument_environment arguments (tgi_bias ids)=Some (FloatingMemrefBinding Binary32 bview)).
  { destruct (tg_bias s) eqn:Bias;[|exists xview;intros X;discriminate X].
    rewrite <-(tgf_bias _ _ _ Facts) in Bias;rewrite Bias in BiasView.
    destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment BiasView) as [bview [Hb _]].
    exists bview;intros _;exact Hb. }
  destruct BiasBound as [bview Hb].
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment OutputView) as [output_view [ViewBound _]].
  destruct (wf_position_from_sound _ _ _ _ OutputPosition) as [_ [out_type ViewAt]];rewrite Nat.sub_0_r in ViewAt.
  destruct (ParameterEnvironment _ _ _ ViewAt) as [view_binding [ViewValue ViewKnown]].
  rewrite ViewBound in ViewKnown;injection ViewKnown as <-.
  assert (Output:argument_view values (tgr_output_position recipe)=Some output_view)
    by (unfold argument_view;rewrite ViewValue;reflexivity).
  destruct (wf_position_from_sound _ _ _ _ InputPosition) as [_ [in_type InputAt]];rewrite Nat.sub_0_r in InputAt.
  destruct (ParameterEnvironment _ _ _ InputAt) as [input_binding [InputValue InputKnown]].
  rewrite Hx in InputKnown;injection InputKnown as <-.
  assert (InputArgument:argument_view values (tgr_input_position recipe)=Some xview)
    by (unfold argument_view;rewrite InputValue;reflexivity).
  destruct (wf_position_from_sound _ _ _ _ WeightPosition) as [_ [weight_type WeightAt]];rewrite Nat.sub_0_r in WeightAt.
  destruct (ParameterEnvironment _ _ _ WeightAt) as [weight_binding [WeightValue WeightKnown]].
  rewrite Hw in WeightKnown;injection WeightKnown as <-.
  assert (WeightArgument:argument_view values (tgr_weight_position recipe)=Some wview)
    by (unfold argument_view;rewrite WeightValue;reflexivity).
  (* Index sizes of the source. *)
  assert (Sizes:tg_source_sizes s rows).
  { unfold tg_source_sizes.
    assert (RowsIn:(rows*Z.of_nat (tg_in_channels s*tg_plane s)<=(upper-1)*Z.of_nat (tg_in_channels s*tg_plane s))%Z)
      by (apply Z.mul_le_mono_nonneg_r;lia).
    assert (RowsOut:(rows*Z.of_nat (tg_out_plane s)<=(upper-1)*Z.of_nat (tg_out_plane s))%Z)
      by (apply Z.mul_le_mono_nonneg_r;lia).
    set (A:=Z.of_nat (tg_in_channels s*tg_plane s)) in *;set (B:=Z.of_nat (tg_out_plane s)) in *.
    set (C:=(Z.of_nat (tg_out_channels s)*Z.of_nat (tg_terms s))%Z) in *.
    set (D:=(Z.of_nat (tg_terms s)*Z.of_nat (tg_plane s))%Z) in *.
    set (E:=(rows*A)%Z) in *;set (F:=((upper-1)*A)%Z) in *;set (G:=(rows*B)%Z) in *;set (H:=((upper-1)*B)%Z) in *.
    lia. }
  destruct (tg_source_kernel_bytes syntax ids s parameters (tgr_output_position recipe) cfg context Facts
    OutputView ReadViews (ex_intro _ out_type ViewAt) (argument_environment arguments) (session_schema _ session) values entries
    output_view xview wview bview rows budget [] final Contract Flag ParameterEnvironment Output ContextChecked Hx Hw Hb RowsKnown
    ltac:(lia) Sizes Run) as [_ [allocation [Present Bytes]]].
  set (n:=Z.to_nat rows).
  assert (Seq:Z.to_nat (rows*Z.of_nat (tg_out_plane s))=(n*tg_out_plane s)%nat) by (unfold n;lia).
  rewrite Seq in Bytes.
  exists recipe,n,output_view,xview,wview,bview,allocation,final.
  split;[exact Index|split;[exact Recipe|split;[exact InputArgument|split;[exact WeightArgument|]]]].
  split;[exact Execute|split;[exact Present|split]].
  { rewrite <-(tg_reference_cells_ext (tg_source_payload ids s cfg context memory xview wview bview)
      (tg_value_payload s cfg context memory xview wview bview)).
    - exact Bytes.
    - intros o _;unfold tg_source_payload,tg_value_payload,tg_value_word;f_equal.
      exact (tg_source_word_value syntax ids s cfg context memory xview wview bview o Facts). }
  (* The machine. *)
  assert (Valid:forall view,tc_words_valid (tc_view_words cfg context memory view))
    by (intros view i;apply tc_load_word_valid).
  assert (ShapeValid:tg_shape_validb s=true) by exact (tgf_shape _ _ _ Facts).
  assert (GridPos:(0<grid)%nat) by (unfold grid;rewrite GridIs;lia).
  cbv zeta.
  split.
  - exact (tg_finished_run_exists native s g n grid _ _ _ ShapeValid GeometryValid GridPos params Admissible Conforming Responds (Valid wview)
      (Valid xview) tg_initial (tg_initial_inv native s g n grid _ _ _ GridPos)).
  - intros actions state Runs Maximal.
    pose proof (tg_run_inv_preserved native s g n grid _ _ _ ShapeValid GeometryValid GridPos actions tg_initial state
      (tg_initial_inv native s g n grid _ _ _ GridPos) Runs) as Inv.
    pose proof (tg_maximal_finished native s g n grid _ _ _ ShapeValid GeometryValid GridPos params Admissible Conforming Responds (Valid wview)
      (Valid xview) state Inv Maximal) as Done.
    split;[exact Done|].
    intros idx Idx r b oc j.
    exact (tg_finished_outputs_related_at params Admissible native s g n grid _ _ _ state Conforming ShapeValid GeometryValid GridPos (Valid wview)
      (Valid xview) Inv Done idx Idx).
Qed.
Lemma tr_conv_refinement_views : forall target (session:source_session target) premises bits sites source function plan
  values entries native,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  let original:=source_api_native_origin target session in
  tr_native_plan_of premises (Some original) bits
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  let s:=tgp_shape plan in let g:=tgp_geometry plan in let grid:=tgp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists recipe rows output_view xview wview bview allocation final,
  source_contract_index target=Index64 /\ tg_check_recipe function=Some recipe /\
  argument_view values (tgr_input_position recipe)=Some xview /\
  argument_view values (tgr_weight_position recipe)=Some wview /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (tg_value_payload s cfg context memory xview wview bview) (seq 0 (rows*tg_out_plane s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  let e:=tc_view_words cfg context memory bview in
  (exists actions state,tg_run native s g rows grid w x e actions tg_initial state /\ tg_finished s g rows grid state) /\
  (forall actions state,tg_run native s g rows grid w x e actions tg_initial state ->
    (forall action next,~tg_step native s g rows grid w x e action state next) ->
    tg_finished s g rows grid state /\ tg_outputs_related s cfg context memory xview wview bview rows state).
Proof. exact (tr_conv_refinement_views_at _ a100_tc_profile_admissible). Qed.

Theorem source_api_tf32_row_conv_refinement_at : forall params,tc_profile_admissible params -> forall target (session:source_session target) bits sites source function plan
  values entries native premises,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  let original:=source_api_native_origin target session in
  tr_native_plan_of premises (Some original) bits
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  value_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values premises ->
  normal_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values (premises_normal premises) ->
  let s:=tgp_shape plan in let g:=tgp_geometry plan in let grid:=tgp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview bview allocation final,
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (tg_value_payload s cfg context memory xview wview bview) (seq 0 (rows*tg_out_plane s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  let e:=tc_view_words cfg context memory bview in
  (forall t,tg_guardb s g w x t=true) /\
  (exists actions state,tg_run_native native s g rows grid w x e actions tg_initial state /\ tg_finished s g rows grid state) /\
  (forall actions state,tg_run_native native s g rows grid w x e actions tg_initial state ->
    (forall action next,~tg_step_native native s g rows grid w x e action state next) ->
    tg_finished s g rows grid state /\ tg_outputs_related_at params s cfg context memory xview wview bview rows state).
Proof.
  intros params Admissible target session bits sites source function plan values entries native premises Conforming Responds original Selected
    BoundPlan Input Premises Normals s g grid cfg context memory.
  pose proof (tr_native_plan_discharge _ _ _ _ _ _ _ Selected) as Discharge.
  destruct (tr_conv_refinement_views_at params Admissible target session premises bits sites source function plan values entries native Conforming
    Responds Selected BoundPlan Input) as [recipe [rows [output_view [xview [wview [bview [allocation [final
      [Index [Recipe [InputArgument [WeightArgument [Execute [Present [Bytes Machine]]]]]]]]]]]]]]].
  rewrite Index in Premises,Normals.
  unfold tg_premises_dischargeb in Discharge;rewrite Recipe in Discharge.
  apply Bool.andb_true_iff in Discharge as [InputCovered WeightCovered].
  pose proof (tg_premise_words_small _ _ _ _ _ _ _ Premises WeightCovered WeightArgument) as W.
  pose proof (tg_premise_words_small _ _ _ _ _ _ _ Premises InputCovered InputArgument) as X.
  pose proof (tg_premise_words_normal _ _ _ _ _ _ _ Normals WeightCovered WeightArgument) as WN.
  pose proof (tg_premise_words_normal _ _ _ _ _ _ _ Normals InputCovered InputArgument) as XN.
  cbv zeta in Machine;destruct Machine as [Exists Maximal].
  exists rows,output_view,xview,wview,bview,allocation,final.
  split;[exact Execute|split;[exact Present|split;[exact Bytes|]]].
  cbv zeta;split;[|split].
  - intros t;apply tg_guard_discharged;assumption.
  - destruct Exists as [actions [state [Run Done]]].
    exists actions,state;split;[apply (tg_run_discharged native s g rows grid _ _ _ W X WN XN);exact Run|exact Done].
  - intros actions state Run Stuck.
    apply (Maximal actions state);[apply (tg_run_discharged native s g rows grid _ _ _ W X WN XN);exact Run|].
    intros action next Step;apply (Stuck action next);apply (tg_step_discharged native s g rows grid _ _ _ W X WN XN);exact Step.
Qed.
Theorem source_api_tf32_row_conv_refinement : forall target (session:source_session target) bits sites source function plan
  values entries native premises,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  let original:=source_api_native_origin target session in
  tr_native_plan_of premises (Some original) bits
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  value_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values premises ->
  normal_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values (premises_normal premises) ->
  let s:=tgp_shape plan in let g:=tgp_geometry plan in let grid:=tgp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview bview allocation final,
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (tg_value_payload s cfg context memory xview wview bview) (seq 0 (rows*tg_out_plane s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  let e:=tc_view_words cfg context memory bview in
  (forall t,tg_guardb s g w x t=true) /\
  (exists actions state,tg_run_native native s g rows grid w x e actions tg_initial state /\ tg_finished s g rows grid state) /\
  (forall actions state,tg_run_native native s g rows grid w x e actions tg_initial state ->
    (forall action next,~tg_step_native native s g rows grid w x e action state next) ->
    tg_finished s g rows grid state /\ tg_outputs_related s cfg context memory xview wview bview rows state).
Proof. exact (source_api_tf32_row_conv_refinement_at _ a100_tc_profile_admissible). Qed.

(** ** Packed slots (#534)
    For a stage mapped by [contraction.tf32_row_packed] ([tr_packed_requestedb]) the printer prints the packed kernel: the
    guard-free packed machine
    (spec/machine/Tf32ConvPacked.v) on the [tr_selected_geometry] channel block and slot count.
    [source_api_tf32_row_conv_packed_refinement] is [source_api_tf32_row_conv_refinement] for that machine: the same
    source execution and bytes, a finished packed run exists, and every maximal packed run publishes every output
    once within [tg_output_budget] of its source chain. *)
Lemma tr_native_plan_machine : forall premises origin bits flags sites function plan,
  tr_native_plan_of premises origin bits flags sites function=Some plan ->
  tg_shape_validb (tgp_shape plan)=true /\ tg_geometry_validb (tgp_shape plan) (tgp_geometry plan)=true /\ (0<tgp_grid plan)%nat.
Proof.
  intros premises origin bits flags sites function plan Selected.
  destruct (tr_native_plan_requires_recipe _ _ _ _ _ _ _ Selected)
    as [_ [recipe [_ [_ [Recipe [_ [_ [ShapeIs [GeometryIs [block [gridz [_ [_ [_ [_ [_ [_ [GridPositive [GridIs _]]]]]]]]]]]]]]]]]]].
  destruct (tg_check_recipe_sound _ _ Recipe) as [_ SourceRecipe].
  destruct (tg_source_recipe_sound _ _ _ _ _ _ _ _ _ SourceRecipe) as [_ [_ [_ [SourceChecked _]]]].
  pose proof (tgf_shape _ _ _ (tg_source_checkb_sound _ _ _ SourceChecked)) as Valid.
  rewrite <-ShapeIs in Valid.
  split;[exact Valid|split;[rewrite GeometryIs,<-ShapeIs;apply tr_selected_geometry_valid;exact Valid|rewrite GridIs;lia]].
Qed.

Theorem source_api_tf32_row_conv_packed_refinement_at : forall params,tc_profile_admissible params -> forall target (session:source_session target) bits sites source function plan
  values entries native premises,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  let original:=source_api_native_origin target session in
  tr_native_plan_of premises (Some original) bits
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  value_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values premises ->
  normal_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values (premises_normal premises) ->
  let s:=tgp_shape plan in let g:=tgp_geometry plan in let grid:=tgp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview bview allocation final,
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (tg_value_payload s cfg context memory xview wview bview) (seq 0 (rows*tg_out_plane s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  let e:=tc_view_words cfg context memory bview in
  (exists actions state,tgk_run native s g rows grid w x e actions tg_initial state /\ tgk_finished s g rows grid state) /\
  (forall actions state,tgk_run native s g rows grid w x e actions tg_initial state ->
    (forall action next,~tgk_step native s g rows grid w x e action state next) ->
    tgk_finished s g rows grid state /\ tg_outputs_related_at params s cfg context memory xview wview bview rows state).
Proof.
  intros params Admissible target session bits sites source function plan values entries native premises Conforming Responds original Selected
    BoundPlan Input Premises Normals s g grid cfg context memory.
  pose proof (tr_native_plan_discharge _ _ _ _ _ _ _ Selected) as Discharge.
  destruct (tr_native_plan_machine _ _ _ _ _ _ _ Selected) as [ShapeValid [GeometryValid GridPos]].
  destruct (tr_conv_refinement_views_at params Admissible target session premises bits sites source function plan values entries native Conforming
    Responds Selected BoundPlan Input) as [recipe [rows [output_view [xview [wview [bview [allocation [final
      [Index [Recipe [InputArgument [WeightArgument [Execute [Present [Bytes _]]]]]]]]]]]]]]].
  rewrite Index in Premises,Normals.
  unfold tg_premises_dischargeb in Discharge;rewrite Recipe in Discharge.
  apply Bool.andb_true_iff in Discharge as [InputCovered WeightCovered].
  pose proof (tg_premise_words_small _ _ _ _ _ _ _ Premises WeightCovered WeightArgument) as W.
  pose proof (tg_premise_words_small _ _ _ _ _ _ _ Premises InputCovered InputArgument) as X.
  pose proof (tg_premise_words_normal _ _ _ _ _ _ _ Normals WeightCovered WeightArgument) as WN.
  pose proof (tg_premise_words_normal _ _ _ _ _ _ _ Normals InputCovered InputArgument) as XN.
  assert (Valid:forall view,tc_words_valid (tc_view_words cfg context memory view))
    by (intros view i;apply tc_load_word_valid).
  exists rows,output_view,xview,wview,bview,allocation,final.
  split;[exact Execute|split;[exact Present|split;[exact Bytes|]]].
  cbv zeta;split.
  - exact (tgk_native_run_exists native s g rows grid _ _ _ ShapeValid GeometryValid GridPos params Admissible Conforming Responds (Valid wview)
      (Valid xview) WN XN W X).
  - intros actions state Run Stuck.
    destruct (tgk_native_maximal_at params Admissible native s g rows grid _ _ _ ShapeValid GeometryValid GridPos Conforming Responds (Valid wview)
      (Valid xview) WN XN W X actions state Run Stuck) as [Done Related].
    split;[exact Done|].
    intros idx Idx;exact (Related idx Idx).
Qed.
Theorem source_api_tf32_row_conv_packed_refinement : forall target (session:source_session target) bits sites source function plan
  values entries native premises,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  let original:=source_api_native_origin target session in
  tr_native_plan_of premises (Some original) bits
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  value_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values premises ->
  normal_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values (premises_normal premises) ->
  let s:=tgp_shape plan in let g:=tgp_geometry plan in let grid:=tgp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview bview allocation final,
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (tg_value_payload s cfg context memory xview wview bview) (seq 0 (rows*tg_out_plane s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  let e:=tc_view_words cfg context memory bview in
  (exists actions state,tgk_run native s g rows grid w x e actions tg_initial state /\ tgk_finished s g rows grid state) /\
  (forall actions state,tgk_run native s g rows grid w x e actions tg_initial state ->
    (forall action next,~tgk_step native s g rows grid w x e action state next) ->
    tgk_finished s g rows grid state /\ tg_outputs_related s cfg context memory xview wview bview rows state).
Proof. exact (source_api_tf32_row_conv_packed_refinement_at _ a100_tc_profile_admissible). Qed.
