(** * Native wide TF32 [wgmma] GEMM kernels (emit/WgmmaWideGemmPrinter.v, #598,
    part of #594 and #560) refine the immutable admitted source numerically.
    The wide kernels run 384 threads per block (a TMA producer warpgroup and
    two consumer warpgroups) over [128 x NT] block tiles: single TF32 with
    [NT = 256] and split TF32 with accumulator promotion with [NT = 192].
    For every caller accepted by the original contract:
    - the source run writes the declared chain of every active output
      (single-TF32 or split chain, as the recipe selects) and nothing else;
    - with at least one active row, the wide machine instance of the caller
      ([ww_shape], [wgg_a], [wgg_b]; for split, its expanded instance) has a
      valid shape and, for every 1024-byte aligned shared base whose operand
      ring fits the 18-bit window ([ww_base_validb]), the printed plan
      ([ww_plan]) has valid descriptors for every tile;
    - every run of the wide machine from the initial state
      (spec/machine/WgmmaWideContraction.v: [ww_run], [wws_run]), with that
      plan, publishes only active outputs, and each published word is the
      source word, or both are finite and within [wgg_output_budget]
      (single) or [wsg_output_budget] (split) FP32 units of each other.

    The device premise [wgmma_tf32_numerical_conformance params] is an
    explicit hypothesis; the [_documented] theorems instantiate it at the
    documented-derived H100 parameters. As for the [64 x 128] kernels there
    is no [wgmma] progress premise. The correspondence between the printed
    MLIR/PTX and the machine (the producer warpgroup, TMA, the rounding
    pass, mbarriers and their phases, register reallocation, named barriers,
    fences, [wgmma] groups and waits, the promotion, the vote) remains the
    external printer and backend boundary. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR RuntimeStructured NormalizedDeclarations NormalizedStructured
 ExecutionOutcome StaticTypes RuntimeTypes.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory KernelArguments Memref MemoryEquivalence I32Subgroup
 LaunchContext SerialInvocation.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm WgmmaTf32Contraction WgmmaSplitTf32Contraction
 WgmmaWideContraction.
From Kcert.Spec.target Require Import Tf32Numerics WgmmaTf32Numerics.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.SourceAdmission base.NativeArgumentSeparation execution.IterationControl
 memory.NativeIndexBounds execution.StructuredEquality integer.SubgroupNativeOrigin integer.SubgroupCallerViews
 integer.I32SubgroupMemory.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized WarpFoldLaunch WarpFoldKernelBytes.
From Kcert.Analyses.tf32mma Require Import Tf32MmaChain Tf32MmaOutput Tf32SourceTemplate Tf32SourceValues.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry GemmSourceTemplate GemmSourceFacts
 GemmSourceKernel GemmSourceValues GemmRecipe GemmSourceIteration GemmSourcePrefix.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics.
From Kcert.Analyses.wgmma Require Import WgmmaLayout WgmmaTf32Output WgmmaGemmPlan WgmmaTmaStaging WgmmaSplitOutput
 WgmmaWidePlan.
From Kcert.Analyses.numerics Require Import WgmmaSplitNumerics.
From Kcert.Analyses.numerics Require Import WgmmaGemmNumerics.
From Kcert.Analyses.numerics Require Import WgmmaWideNumerics.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan.
From Kcert.Emit Require Import WgmmaTf32GemmPrinter WgmmaWideGemmPrinter ContractBoundsPrinter SubgroupNativeAdmission.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi
 SourceSubgroupAdmission SourceWarpFoldAdmission.
From Kcert.Core Require Import OrderedTileGemmRefinement.
Import ListNotations.

(** ** Single TF32 *)
Theorem source_api_tf32_wgmma_wide_refinement_at : forall params,wg_profile_admissible params ->
  forall target (session:source_session target) bits sites source function plan values entries native,
  wgmma_tf32_numerical_conformance params native ->
  let original:=source_api_native_origin target session in
  ww_native_plan_of (Some original) bits
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan -> wwp_split plan=false ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  let gs:=wwp_shape plan in let grid:=wwp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows kact output_view aview bview allocation final,
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  let A:=tc_view_words cfg context memory aview in let B:=tc_view_words cfg context memory bview in
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun index=>encode_integer (config_byte_order cfg) Store32
      (gt_chain gs A B kact (index/gt_columns gs) (index mod gt_columns gs))) (seq 0 (rows*gt_columns gs))
      (allocation_cells allocation))) /\
  ((0<rows)%nat ->
    wg_shape_validb (ww_shape (ww_single_kind (wwp_narrow plan)) gs rows kact)=true /\
    (forall base tile,ww_base_validb (ww_single_kind (wwp_narrow plan)) base=true ->
      wg_plan_validb (ww_shape (ww_single_kind (wwp_narrow plan)) gs rows kact) (ww_plan (ww_single_kind (wwp_narrow plan)) (ww_shape (ww_single_kind (wwp_narrow plan)) gs rows kact) grid base) tile=true) /\
    (forall base actions state,
      ww_run native (ww_shape (ww_single_kind (wwp_narrow plan)) gs rows kact) (ww_plan (ww_single_kind (wwp_narrow plan)) (ww_shape (ww_single_kind (wwp_narrow plan)) gs rows kact) grid base) grid
        (wgg_a gs A kact) (wgg_b gs B kact) actions wg_initial state ->
      ww_outputs_related params (wwp_narrow plan) gs A B rows kact state)).
Proof.
  intros params Admissible target session bits sites source function plan values entries native Conforming original Selected Kind BoundPlan Input
    gs grid cfg context memory.
  destruct (ww_native_plan_requires_recipe _ _ _ _ _ _ Selected)
    as [actual [recipe [Origin [Bits [RecipeOf [Matches [Flag
      [block [gridz [a_extent [b_extent [c_extent [rows_upper [count_upper [Dimensions [AExtent [BExtent [CExtent
      [RowsSite [CountSite [ShapeIs [Block [GridPositive [GridIs [CountLimit [Extents TmaShape]]]]]]]]]]]]]]]]]]]]]]]]]].
  rewrite Kind in RecipeOf,CountLimit;cbn [ww_kact_limit] in CountLimit.
  destruct (ww_recipe_of_sound _ _ _ RecipeOf) as [[_ [_ Recipe]]|[Contra _]];[|discriminate].
  injection Origin as <-.
  fold gs in ShapeIs,Extents.
  destruct (wg_check_recipe_sound _ _ Recipe) as [GmRecipe Tf32].
  destruct (wg_recipe_tf32b_facts _ Tf32) as [ArithIs [MaskIs [FormAt [FormAb FormBatched]]]].
  destruct (gm_check_recipe_sound _ _ GmRecipe) as [Decoded SourceRecipe].
  destruct (gm_source_recipe_sound _ _ _ _ _ _ SourceRecipe)
    as [Described [Ids [Arith [Dims [SourceChecked [APosition [BPosition [CPosition [RowsPosition [CountPosition
      [Views [RowsAt CountAt]]]]]]]]]]]].
  set (syntax:=gmr_syntax recipe) in *;set (ids:=gmr_ids recipe) in *;set (arith:=gmr_arith recipe) in *;
    set (d:=gmr_dims recipe) in *;set (positions:=gmr_positions recipe) in *.
  set (form:=gm_form_of syntax) in *.
  pose proof (gm_source_checkb_sound _ _ _ _ _ SourceChecked) as Facts.
  pose proof (gsf_columns_positive _ _ _ _ _ Facts) as ColumnsPositive.
  assert (Consistent:gm_batch_consistent form d).
  { split;[exact (gsf_brows_positive _ _ _ _ _ Facts)|intros Unbatched;exact (proj1 (gsf_batch_absent _ _ _ _ _ Facts Unbatched))]. }
  pose proof (proj1 (gsf_batch_absent _ _ _ _ _ Facts FormBatched)) as BrowsZero.
  unfold gm_views_checkb in Views;repeat rewrite Bool.andb_true_iff in Views.
  destruct Views as [[[AView BView] OutputView] ReadViews].
  unfold gm_origin_matchesb in Matches.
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
  set (parameters:=decoded_function_parameters (gmr_decoded recipe)) in *.
  (* The caller bounds on [rows] and [kact]. *)
  destruct (gt_site_upper_member _ _ _ _ RowsSite) as [RowsMember RowsUpper].
  destruct (gt_site_upper_member _ _ _ _ CountSite) as [CountMember CountUpper].
  pose proof (subgroup_bound_plan_upper _ _ _ _ _ _ _ _ BoundPlan RowsMember) as RowsBound.
  pose proof (subgroup_bound_plan_upper _ _ _ _ _ _ _ _ BoundPlan CountMember) as CountBoundPlan.
  rewrite SameParameters in RowsBound,CountBoundPlan.
  destruct (native_index_upper_sound _ _ _ _ _ _ _ _ Contract RowsBound) as [rows [RowsValue [_ [RowsRange _]]]].
  destruct (native_index_upper_sound _ _ _ _ _ _ _ _ Contract CountBoundPlan) as [kact [CountValue [_ [CountRange _]]]].
  destruct (ParameterEnvironment _ _ _ RowsAt) as [rows_binding [RowsBinding RowsKnown]].
  rewrite RowsValue in RowsBinding;injection RowsBinding as <-.
  destruct (ParameterEnvironment _ _ _ CountAt) as [count_binding [CountBinding CountKnown]].
  rewrite CountValue in CountBinding;injection CountBinding as <-.
  (* Views. *)
  rewrite SameParameters in Flag;apply wf_noalias_mask_selected in Flag.
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment AView) as [aview [Ha _]].
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment BView) as [bview [Hb _]].
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment OutputView) as [output_view [ViewBound _]].
  destruct (wf_position_from_sound _ _ _ _ CPosition) as [_ [out_type ViewAt]];rewrite Nat.sub_0_r in ViewAt.
  destruct (ParameterEnvironment _ _ _ ViewAt) as [view_binding [ViewValue ViewKnown]].
  rewrite ViewBound in ViewKnown;injection ViewKnown as <-.
  assert (Output:argument_view values (gpos_c positions)=Some output_view)
    by (unfold argument_view;rewrite ViewValue;reflexivity).
  (* Source sizes. *)
  rewrite ShapeIs in Extents;unfold wg_recipe_shape in Extents.
  assert (Sizes:gm_source_sizes form d rows kact)
    by exact (gm_plan_sizes form arith d _ _ rows_upper count_upper a_extent b_extent c_extent rows kact Extents Consistent
      (gsf_ab_batched _ _ _ _ _ Facts)
      RowsUpper CountUpper RowsRange CountRange).
  set (N:=Z.of_nat (gmd_columns d)) in *.
  destruct (gm_source_kernel_bytes form arith syntax ids d parameters (gpos_c positions) cfg context Facts OutputView ReadViews
    (ex_intro _ out_type ViewAt) (argument_environment arguments) (session_schema _ session) values entries output_view aview bview
    rows kact budget [] final Contract Flag ParameterEnvironment Output ContextChecked Ha Hb RowsKnown ltac:(lia)
    CountKnown ltac:(lia) Sizes Run)
    as [_ [allocation [Present Bytes]]].
  set (n:=Z.to_nat rows);set (k:=Z.to_nat kact).
  assert (Seq:Z.to_nat (rows*N)=(n*gmd_columns d)%nat) by (unfold n,N;lia).
  fold N in Bytes;rewrite Seq in Bytes.
  (* The machine shape is the source's. *)
  assert (MachineShape:gs=gm_machine_shape form arith d (gm_mask_of syntax) (Z.to_nat (rows_upper-1)))
    by (rewrite ShapeIs;reflexivity).
  assert (OutputChain:forall A B r c,gt_output gs A B k r c=gt_chain gs A B k r c).
  { intros A B r c;unfold gt_output;rewrite MachineShape;cbn [gt_mask gm_machine_shape];fold syntax in MaskIs;rewrite MaskIs;reflexivity. }
  assert (SourceWord:forall index,gm_source_word form arith syntax d cfg context memory aview bview kact index=
    gt_chain gs (tc_view_words cfg context memory aview) (tc_view_words cfg context memory bview) k
      (index/gt_columns gs) (index mod gt_columns gs)).
  { intros index;rewrite <-OutputChain,MachineShape;cbn [gm_machine_shape gt_columns].
    replace kact with (Z.of_nat k) by (unfold k;lia);apply gm_source_word_value;[exact ColumnsPositive|exact Consistent]. }
  exists n,k,output_view,aview,bview,allocation,final.
  split;[exact Execute|split;[exact Present|]].
  cbv zeta.
  assert (Columns:gt_columns gs=gmd_columns d) by (rewrite MachineShape;reflexivity).
  split.
  - (* the source bytes *)
    rewrite Columns.
    erewrite gt_reference_cells_ext;[exact Bytes|].
    intros index _;unfold gm_source_payload;rewrite SourceWord,Columns;reflexivity.
  - (* the machine *)
    intros Rows.
    assert (Valid:forall view,tc_words_valid (tc_view_words cfg context memory view))
      by (intros view i;apply tc_load_word_valid).
    assert (GsArith:gt_arith gs=GtTf32) by (rewrite MachineShape;exact ArithIs).
    assert (GsUnbatched:gt_batch_rows (gt_operands gs)=0%nat) by (rewrite MachineShape;exact BrowsZero).
    assert (Limit:(k<=wg_depth_limit)%nat) by (unfold wg_kact_limit,wg_depth_limit in CountLimit;unfold k,wg_depth_limit;lia).
    exact (ww_caller_machine_at params Admissible native (wwp_narrow plan) gs grid _ _ n k Conforming GsArith GsUnbatched
      ltac:(rewrite Columns;exact ColumnsPositive) Limit (Valid aview) (Valid bview) Rows).
Qed.

Theorem source_api_tf32_wgmma_wide_refinement_documented : forall target (session:source_session target) bits sites source function plan
  values entries native,
  h100_wgmma_tf32_documented_conformance native ->
  let original:=source_api_native_origin target session in
  ww_native_plan_of (Some original) bits
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan -> wwp_split plan=false ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  let gs:=wwp_shape plan in let grid:=wwp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows kact output_view aview bview allocation final,
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  let A:=tc_view_words cfg context memory aview in let B:=tc_view_words cfg context memory bview in
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun index=>encode_integer (config_byte_order cfg) Store32
      (gt_chain gs A B kact (index/gt_columns gs) (index mod gt_columns gs))) (seq 0 (rows*gt_columns gs))
      (allocation_cells allocation))) /\
  ((0<rows)%nat ->
    wg_shape_validb (ww_shape (ww_single_kind (wwp_narrow plan)) gs rows kact)=true /\
    (forall base tile,ww_base_validb (ww_single_kind (wwp_narrow plan)) base=true ->
      wg_plan_validb (ww_shape (ww_single_kind (wwp_narrow plan)) gs rows kact) (ww_plan (ww_single_kind (wwp_narrow plan)) (ww_shape (ww_single_kind (wwp_narrow plan)) gs rows kact) grid base) tile=true) /\
    (forall base actions state,
      ww_run native (ww_shape (ww_single_kind (wwp_narrow plan)) gs rows kact) (ww_plan (ww_single_kind (wwp_narrow plan)) (ww_shape (ww_single_kind (wwp_narrow plan)) gs rows kact) grid base) grid
        (wgg_a gs A kact) (wgg_b gs B kact) actions wg_initial state ->
      ww_outputs_related wgmma_tf32_documented_parameters (wwp_narrow plan) gs A B rows kact state)).
Proof. exact (source_api_tf32_wgmma_wide_refinement_at _ wgmma_documented_machine_admissible). Qed.

(** ** Split TF32 with accumulator promotion *)
Theorem source_api_split_tf32_wgmma_wide_refinement_at : forall params,wsp_profile_admissible params ->
  forall target (session:source_session target) bits sites source function plan values entries native,
  wgmma_tf32_numerical_conformance params native ->
  let original:=source_api_native_origin target session in
  ww_native_plan_of (Some original) bits
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan -> wwp_split plan=true ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  let gs:=wwp_shape plan in let grid:=wwp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows kact output_view aview bview allocation final,
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  let A:=tc_view_words cfg context memory aview in let B:=tc_view_words cfg context memory bview in
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun index=>encode_integer (config_byte_order cfg) Store32
      (gt_chain gs A B kact (index/gt_columns gs) (index mod gt_columns gs))) (seq 0 (rows*gt_columns gs))
      (allocation_cells allocation))) /\
  ((0<rows)%nat ->
    wsp_shape_validb (ww_shape WwSplit gs rows kact)=true /\
    (forall base tile,ww_base_validb WwSplit base=true ->
      wg_plan_validb (wsp_shape (ww_shape WwSplit gs rows kact)) (ww_plan WwSplit (ww_shape WwSplit gs rows kact) grid base) tile=true) /\
    (forall base actions state,
      wws_run native (ww_shape WwSplit gs rows kact) (ww_plan WwSplit (ww_shape WwSplit gs rows kact) grid base) grid
        (wgg_a gs A kact) (wgg_b gs B kact) actions wg_initial state ->
      wws_outputs_related params gs A B rows kact state)).
Proof.
  intros params Admissible target session bits sites source function plan values entries native Conforming original Selected Kind BoundPlan Input
    gs grid cfg context memory.
  destruct (ww_native_plan_requires_recipe _ _ _ _ _ _ Selected)
    as [actual [recipe [Origin [Bits [RecipeOf [Matches [Flag
      [block [gridz [a_extent [b_extent [c_extent [rows_upper [count_upper [Dimensions [AExtent [BExtent [CExtent
      [RowsSite [CountSite [ShapeIs [Block [GridPositive [GridIs [CountLimit [Extents TmaShape]]]]]]]]]]]]]]]]]]]]]]]]]].
  rewrite Kind in RecipeOf,CountLimit;cbn [ww_kact_limit] in CountLimit.
  destruct (ww_recipe_of_sound _ _ _ RecipeOf) as [[Contra _]|[_ [_ Recipe]]];[discriminate|].
  injection Origin as <-.
  fold gs in ShapeIs,Extents.
  destruct (wgs_check_recipe_sound _ _ Recipe) as [GmRecipe Tf32].
  destruct (wgs_recipe_splitb_facts _ Tf32) as [ArithIs [MaskIs [FormAt [FormAb FormBatched]]]].
  destruct (gm_check_recipe_sound _ _ GmRecipe) as [Decoded SourceRecipe].
  destruct (gm_source_recipe_sound _ _ _ _ _ _ SourceRecipe)
    as [Described [Ids [Arith [Dims [SourceChecked [APosition [BPosition [CPosition [RowsPosition [CountPosition
      [Views [RowsAt CountAt]]]]]]]]]]]].
  set (syntax:=gmr_syntax recipe) in *;set (ids:=gmr_ids recipe) in *;set (arith:=gmr_arith recipe) in *;
    set (d:=gmr_dims recipe) in *;set (positions:=gmr_positions recipe) in *.
  set (form:=gm_form_of syntax) in *.
  pose proof (gm_source_checkb_sound _ _ _ _ _ SourceChecked) as Facts.
  pose proof (gsf_columns_positive _ _ _ _ _ Facts) as ColumnsPositive.
  assert (Consistent:gm_batch_consistent form d).
  { split;[exact (gsf_brows_positive _ _ _ _ _ Facts)|intros Unbatched;exact (proj1 (gsf_batch_absent _ _ _ _ _ Facts Unbatched))]. }
  pose proof (proj1 (gsf_batch_absent _ _ _ _ _ Facts FormBatched)) as BrowsZero.
  unfold gm_views_checkb in Views;repeat rewrite Bool.andb_true_iff in Views.
  destruct Views as [[[AView BView] OutputView] ReadViews].
  unfold gm_origin_matchesb in Matches.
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
  set (parameters:=decoded_function_parameters (gmr_decoded recipe)) in *.
  (* The caller bounds on [rows] and [kact]. *)
  destruct (gt_site_upper_member _ _ _ _ RowsSite) as [RowsMember RowsUpper].
  destruct (gt_site_upper_member _ _ _ _ CountSite) as [CountMember CountUpper].
  pose proof (subgroup_bound_plan_upper _ _ _ _ _ _ _ _ BoundPlan RowsMember) as RowsBound.
  pose proof (subgroup_bound_plan_upper _ _ _ _ _ _ _ _ BoundPlan CountMember) as CountBoundPlan.
  rewrite SameParameters in RowsBound,CountBoundPlan.
  destruct (native_index_upper_sound _ _ _ _ _ _ _ _ Contract RowsBound) as [rows [RowsValue [_ [RowsRange _]]]].
  destruct (native_index_upper_sound _ _ _ _ _ _ _ _ Contract CountBoundPlan) as [kact [CountValue [_ [CountRange _]]]].
  destruct (ParameterEnvironment _ _ _ RowsAt) as [rows_binding [RowsBinding RowsKnown]].
  rewrite RowsValue in RowsBinding;injection RowsBinding as <-.
  destruct (ParameterEnvironment _ _ _ CountAt) as [count_binding [CountBinding CountKnown]].
  rewrite CountValue in CountBinding;injection CountBinding as <-.
  (* Views. *)
  rewrite SameParameters in Flag;apply wf_noalias_mask_selected in Flag.
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment AView) as [aview [Ha _]].
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment BView) as [bview [Hb _]].
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment OutputView) as [output_view [ViewBound _]].
  destruct (wf_position_from_sound _ _ _ _ CPosition) as [_ [out_type ViewAt]];rewrite Nat.sub_0_r in ViewAt.
  destruct (ParameterEnvironment _ _ _ ViewAt) as [view_binding [ViewValue ViewKnown]].
  rewrite ViewBound in ViewKnown;injection ViewKnown as <-.
  assert (Output:argument_view values (gpos_c positions)=Some output_view)
    by (unfold argument_view;rewrite ViewValue;reflexivity).
  (* Source sizes. *)
  rewrite ShapeIs in Extents;unfold wg_recipe_shape in Extents.
  assert (Sizes:gm_source_sizes form d rows kact)
    by exact (gm_plan_sizes form arith d _ _ rows_upper count_upper a_extent b_extent c_extent rows kact Extents Consistent
      (gsf_ab_batched _ _ _ _ _ Facts)
      RowsUpper CountUpper RowsRange CountRange).
  set (N:=Z.of_nat (gmd_columns d)) in *.
  destruct (gm_source_kernel_bytes form arith syntax ids d parameters (gpos_c positions) cfg context Facts OutputView ReadViews
    (ex_intro _ out_type ViewAt) (argument_environment arguments) (session_schema _ session) values entries output_view aview bview
    rows kact budget [] final Contract Flag ParameterEnvironment Output ContextChecked Ha Hb RowsKnown ltac:(lia)
    CountKnown ltac:(lia) Sizes Run)
    as [_ [allocation [Present Bytes]]].
  set (n:=Z.to_nat rows);set (k:=Z.to_nat kact).
  assert (Seq:Z.to_nat (rows*N)=(n*gmd_columns d)%nat) by (unfold n,N;lia).
  fold N in Bytes;rewrite Seq in Bytes.
  (* The machine shape is the source's. *)
  assert (MachineShape:gs=gm_machine_shape form arith d (gm_mask_of syntax) (Z.to_nat (rows_upper-1)))
    by (rewrite ShapeIs;reflexivity).
  assert (OutputChain:forall A B r c,gt_output gs A B k r c=gt_chain gs A B k r c).
  { intros A B r c;unfold gt_output;rewrite MachineShape;cbn [gt_mask gm_machine_shape];fold syntax in MaskIs;rewrite MaskIs;reflexivity. }
  assert (SourceWord:forall index,gm_source_word form arith syntax d cfg context memory aview bview kact index=
    gt_chain gs (tc_view_words cfg context memory aview) (tc_view_words cfg context memory bview) k
      (index/gt_columns gs) (index mod gt_columns gs)).
  { intros index;rewrite <-OutputChain,MachineShape;cbn [gm_machine_shape gt_columns].
    replace kact with (Z.of_nat k) by (unfold k;lia);apply gm_source_word_value;[exact ColumnsPositive|exact Consistent]. }
  exists n,k,output_view,aview,bview,allocation,final.
  split;[exact Execute|split;[exact Present|]].
  cbv zeta.
  assert (Columns:gt_columns gs=gmd_columns d) by (rewrite MachineShape;reflexivity).
  split.
  - (* the source bytes *)
    rewrite Columns.
    erewrite gt_reference_cells_ext;[exact Bytes|].
    intros index _;unfold gm_source_payload;rewrite SourceWord,Columns;reflexivity.
  - (* the machine *)
    intros Rows.
    assert (Valid:forall view,tc_words_valid (tc_view_words cfg context memory view))
      by (intros view i;apply tc_load_word_valid).
    assert (GsArith:gt_arith gs=GtSplitTf32) by (rewrite MachineShape;exact ArithIs).
    assert (GsUnbatched:gt_batch_rows (gt_operands gs)=0%nat) by (rewrite MachineShape;exact BrowsZero).
    assert (Limit:(k<=wsp_depth_limit)%nat) by (unfold wsp_depth_limit in CountLimit;unfold k,wsp_depth_limit;lia).
    exact (wws_caller_machine_at params Admissible native gs grid _ _ n k Conforming GsArith GsUnbatched
      ltac:(rewrite Columns;exact ColumnsPositive) Limit (Valid aview) (Valid bview) Rows).
Qed.

Theorem source_api_split_tf32_wgmma_wide_refinement_documented : forall target (session:source_session target) bits sites source
  function plan values entries native,
  h100_wgmma_tf32_documented_conformance native ->
  let original:=source_api_native_origin target session in
  ww_native_plan_of (Some original) bits
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan -> wwp_split plan=true ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  let gs:=wwp_shape plan in let grid:=wwp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows kact output_view aview bview allocation final,
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  let A:=tc_view_words cfg context memory aview in let B:=tc_view_words cfg context memory bview in
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun index=>encode_integer (config_byte_order cfg) Store32
      (gt_chain gs A B kact (index/gt_columns gs) (index mod gt_columns gs))) (seq 0 (rows*gt_columns gs))
      (allocation_cells allocation))) /\
  ((0<rows)%nat ->
    wsp_shape_validb (ww_shape WwSplit gs rows kact)=true /\
    (forall base tile,ww_base_validb WwSplit base=true ->
      wg_plan_validb (wsp_shape (ww_shape WwSplit gs rows kact)) (ww_plan WwSplit (ww_shape WwSplit gs rows kact) grid base) tile=true) /\
    (forall base actions state,
      wws_run native (ww_shape WwSplit gs rows kact) (ww_plan WwSplit (ww_shape WwSplit gs rows kact) grid base) grid
        (wgg_a gs A kact) (wgg_b gs B kact) actions wg_initial state ->
      wws_outputs_related wgmma_tf32_documented_parameters gs A B rows kact state)).
Proof. exact (source_api_split_tf32_wgmma_wide_refinement_at _ wgmma_documented_split_admissible). Qed.
