(** * The native pre-split TF32 [wgmma] GEMM kernel (emit/WgmmaPresplitGemmPrinter.v, #798 part B3,
    part of #594 and #598) refines the immutable admitted pre-split source numerically.
    The source (spec/machine/PresplitTf32Gemm.v) reads two-plane workspaces
    [A] and [B] and writes the declared pre-split chain [gps_chain] of every
    active output. For every caller accepted by the original contract:
    - the source run writes [gps_chain] of the caller's workspace words at
      every active output and nothing else;
    - with at least one active row, the machine instance of the caller
      ([wpl_shape]: depth [wgg_depth kact], [pad = wgg_pad kact] leading [+0]
      terms, the pre-split words [wps_xa], [wps_xb]) has a valid shape, and for
      every 1024-byte aligned shared base whose two stages fit the 18-bit
      window ([wpl_base_validb]) the printed plan ([wpl_plan]) has valid
      descriptors for every tile;
    - under the fast-path guard of a tile ([wpm_guardb]: [kact mod 4 = 0],
      the TF32 machine guard, and every expanded word a TF32 fixed point) the
      images the printed TMA boxes place are staged images of the expanded
      instance ([wpl_staged]);
    - every run of the pre-split machine from the initial state
      (spec/machine/WgmmaPresplitContraction.v, [wpm_run]) with that plan
      publishes only active outputs, and each published word is the source
      word [gps_chain], or both are finite and within [wx_output_budget]
      FP32 units of each other ([wps_outputs_related]).

    The device premise [wgmma_tf32_numerical_conformance params] is an
    explicit hypothesis; the [_documented] theorem instantiates it at the
    documented-derived H100 parameters. The correspondence between the
    printed MLIR/PTX and the machine (the producer warpgroup, the TMA boxes
    with the 128-byte swizzle and their zero fill, mbarriers and phases,
    register reallocation, named barriers, fences, [wgmma] groups and waits,
    the promotion, the fixed-point fold and the vote) remains the external
    printer and backend boundary. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR RuntimeStructured NormalizedDeclarations NormalizedStructured
 ExecutionOutcome StaticTypes RuntimeTypes.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory KernelArguments Memref MemoryEquivalence I32Subgroup
 LaunchContext SerialInvocation.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm WgmmaTf32Contraction WgmmaSplitTf32Contraction
 WgmmaExpandedTf32Contraction WgmmaWideContraction PresplitTf32Gemm WgmmaPresplitContraction.
From Kcert.Spec.target Require Import Tf32Numerics WgmmaTf32Numerics.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.SourceAdmission base.NativeArgumentSeparation execution.IterationControl
 memory.NativeIndexBounds execution.StructuredEquality integer.SubgroupNativeOrigin integer.SubgroupCallerViews
 integer.I32SubgroupMemory.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized WarpFoldLaunch WarpFoldKernelBytes.
From Kcert.Analyses.tf32mma Require Import Tf32MmaChain Tf32MmaOutput Tf32SourceTemplate Tf32SourceValues.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry GemmSourceTemplate GemmSourceFacts
 GemmSourceKernel GemmSourceValues GemmRecipe GemmPresplitTemplate GemmPresplitKernel GemmPresplitRecipe.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics.
From Kcert.Analyses.wgmma Require Import WgmmaLayout WgmmaTf32Output WgmmaGemmPlan WgmmaSplitOutput WgmmaWidePlan
 WgmmaPresplitWords WgmmaPresplitPlan.
From Kcert.Analyses.numerics Require Import WgmmaSplitNumerics WgmmaGemmNumerics WgmmaPresplitNumerics.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan.
From Kcert.Emit Require Import WgmmaTf32GemmPrinter WgmmaWideGemmPrinter WgmmaPresplitGemmPrinter ContractBoundsPrinter SubgroupNativeAdmission.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi
 SourceSubgroupAdmission SourceWarpFoldAdmission.
From Kcert.Core Require Import OrderedTileGemmRefinement.
Import ListNotations.

(** The machine part for one caller. *)
Theorem wps_caller_machine_at : forall params,wsp_profile_admissible params ->
  forall native (gs:gps_shape) grid (A B:nat->Z) rows kact,
  wgmma_tf32_numerical_conformance params native ->
  (0<gps_columns gs)%nat -> (kact<=gps_pitch gs)%nat -> (gps_pitch gs<=wsp_depth_limit)%nat ->
  tc_words_valid A -> tc_words_valid B -> (0<rows)%nat -> (gps_batch_rows gs mod 128=0)%nat ->
  let s:=wpl_shape gs rows kact in let pad:=wgg_pad kact in
  wsp_shape_validb s=true /\
  (forall base tile,wpl_base_validb base=true -> wg_plan_validb (wsp_shape s) (wpl_plan s grid base) tile=true) /\
  (forall base tile,(0<=base)%Z -> (base mod 1024=0)%Z -> (wpl_batch gs s tile<gps_batches gs)%nat ->
    wpm_guardb (wpl_fast kact) s (wps_xa gs A pad) (wps_xb gs (gps_b_at gs B (wg_tile_row s tile)) pad) tile=true ->
    wg_staged (wsp_shape s) (wpl_plan s grid base) (wx_a s (wps_xa gs A pad))
      (wx_b s (wps_xb gs (gps_b_at gs B (wg_tile_row s tile)) pad)) tile
      (wpl_image_a gs A pad s grid base tile) (wpl_bimage_b gs B pad s grid base tile)) /\
  (forall base actions state,
    wpm_brun native (wpl_fast kact) s (wpl_plan s grid base) grid (wps_xa gs A pad)
      (fun row=>wps_xb gs (gps_b_at gs B row) pad) actions wg_initial state ->
    wps_boutputs_related params s gs A B pad kact state).
Proof.
  intros params Admissible native gs grid A B rows kact Conforming Columns Pitch PitchLimit Av Bv Rows Batch s pad.
  destruct (wpl_shape_facts gs rows kact) as [M8 Depth];fold s in M8,Depth;fold pad in Depth.
  assert (Limit:(wg_depth s<=wsp_depth_limit)%nat) by (apply (wsg_depth_limit kact s Depth);lia).
  split;[|split;[|split]].
  - destruct (wgg_depth_facts kact) as [_ [_ [D32 _]]].
    unfold wsp_shape_validb;repeat rewrite Bool.andb_true_iff.
    repeat split;
      first [apply Nat.eqb_eq;exact M8|reflexivity|apply Nat.eqb_eq;exact M8|apply Nat.ltb_lt;change (wg_depth s) with (wgg_depth kact);lia
      |apply Nat.leb_le;exact Limit|apply Nat.ltb_lt;exact Rows|apply Nat.ltb_lt;exact Columns].
  - intros base tile Base;exact (wpl_plan_valid gs rows kact grid base tile Base).
  - intros base tile B0 B1024 Bt Guard;exact (wpl_bstaged gs A B rows kact grid base tile B0 B1024 Pitch Av Bv Batch Bt Guard).
  - intros base actions state Run.
    exact (wps_brun_related params Admissible native (wpl_fast kact) s (wpl_plan s grid base) grid gs A B pad kact actions
      wg_initial state Conforming (ww_tile_n_valid WwSplit) M8 Limit Depth Av Bv
      (wps_mod128_mod64 _ Batch)
      (fun index word In=>False_ind _ In) Run).
Qed.

(** The size bound of the source from the selection gate. *)
Lemma wp_sizes_from_gate : forall gs rows_upper count_upper rows kact,
  wp_sizes_boundb gs rows_upper count_upper=true -> (0<=rows<rows_upper)%Z -> (0<=kact<count_upper)%Z ->
  (Z.of_nat (gps_pitch gs)+Z.of_nat (gps_columns gs)+Z.of_nat (gps_a_lo gs)+Z.of_nat (gps_b_lo gs)+rows+
   rows*Z.of_nat (gps_pitch gs)+rows*Z.of_nat (gps_columns gs)+Z.of_nat (gps_columns gs)+kact+
   Z.of_nat (gps_columns gs)*Z.of_nat (gps_pitch gs)+rows*Z.of_nat (gps_batch_stride gs)+Z.of_nat (gps_batch_rows gs)+
   Z.of_nat (gps_batch_stride gs)<4611686018427387904)%Z.
Proof.
  intros gs ru cu rows kact Bound R K;unfold wp_sizes_boundb in Bound;cbv zeta in Bound;rewrite !tc_fast_z_spec in Bound;
    apply Z.ltb_lt in Bound.
  assert (rows*Z.of_nat (gps_pitch gs)<=ru*Z.of_nat (gps_pitch gs))%Z by (apply Z.mul_le_mono_nonneg_r;lia).
  assert (rows*Z.of_nat (gps_columns gs)<=ru*Z.of_nat (gps_columns gs))%Z by (apply Z.mul_le_mono_nonneg_r;lia).
  assert (rows*Z.of_nat (gps_batch_stride gs)<=ru*Z.of_nat (gps_batch_stride gs))%Z by (apply Z.mul_le_mono_nonneg_r;lia).
  lia.
Qed.
Lemma wp_gate_facts : forall gs rows_upper count_upper,wp_shape_gateb gs rows_upper count_upper=true ->
  (count_upper-1<=Z.of_nat (gps_pitch gs))%Z /\ (gps_pitch gs<=wsp_depth_limit)%nat /\
  wp_sizes_boundb gs rows_upper count_upper=true /\ (gps_batch_rows gs mod 128=0)%nat.
Proof.
  intros gs ru cu Gate;unfold wp_shape_gateb in Gate;repeat rewrite Bool.andb_true_iff in Gate.
  destruct Gate as [[[[[[[Count Limit] _] _] _] _] Batch] Sizes];rewrite tc_fast_z_spec in Count;
    apply Z.leb_le in Count;apply Nat.leb_le in Limit.
  repeat split;try assumption.
  unfold wp_batch_gateb in Batch;destruct (gps_batch_rows gs) as [|rb];[reflexivity|].
  apply Bool.andb_true_iff in Batch as [R _];apply Nat.eqb_eq in R;exact R.
Qed.

Theorem source_api_presplit_tf32_wgmma_refinement_at : forall params,wsp_profile_admissible params ->
  forall target (session:source_session target) bits sites source function plan values entries native,
  wgmma_tf32_numerical_conformance params native ->
  let original:=source_api_native_origin target session in
  wp_native_plan_of (Some original) bits
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  let gs:=wpp_shape plan in let grid:=wpp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows kact output_view aview bview allocation final,
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  let A:=tc_view_words cfg context memory aview in let B:=tc_view_words cfg context memory bview in
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun index=>encode_integer (config_byte_order cfg) Store32
      (gps_bchain gs A B kact (index/gps_columns gs) (index mod gps_columns gs))) (seq 0 (rows*gps_columns gs))
      (allocation_cells allocation))) /\
  ((0<rows)%nat ->
    let s:=wpl_shape gs rows kact in let pad:=wgg_pad kact in
    wsp_shape_validb s=true /\
    (forall base tile,wpl_base_validb base=true -> wg_plan_validb (wsp_shape s) (wpl_plan s grid base) tile=true) /\
    (forall base tile,(0<=base)%Z -> (base mod 1024=0)%Z -> (wpl_batch gs s tile<gps_batches gs)%nat ->
      wpm_guardb (wpl_fast kact) s (wps_xa gs A pad) (wps_xb gs (gps_b_at gs B (wg_tile_row s tile)) pad) tile=true ->
      wg_staged (wsp_shape s) (wpl_plan s grid base) (wx_a s (wps_xa gs A pad))
        (wx_b s (wps_xb gs (gps_b_at gs B (wg_tile_row s tile)) pad)) tile
        (wpl_image_a gs A pad s grid base tile) (wpl_bimage_b gs B pad s grid base tile)) /\
    (forall base actions state,
      wpm_brun native (wpl_fast kact) s (wpl_plan s grid base) grid (wps_xa gs A pad)
        (fun row=>wps_xb gs (gps_b_at gs B row) pad) actions wg_initial state ->
      wps_boutputs_related params s gs A B pad kact state)).
Proof.
  intros params Admissible target session bits sites source function plan values entries native Conforming original Selected BoundPlan Input
    gs grid cfg context memory.
  destruct (wp_native_plan_requires_recipe _ _ _ _ _ _ Selected)
    as [actual [recipe [Origin [Bits [Split [Recipe [Matches [Flag
      [block [gridz [a_extent [b_extent [c_extent [rows_upper [count_upper [Dimensions [AExtent [BExtent [CExtent
      [RowsSite [CountSite [ShapeIs [Block [GridPositive [GridIs Gate]]]]]]]]]]]]]]]]]]]]]]]]].
  injection Origin as <-.
  fold gs in ShapeIs,Gate.
  destruct (wp_gate_facts _ _ _ Gate) as [CountPitch [PitchLimit [SizeBound BatchRows]]].
  destruct (gps_check_recipe_sound _ _ Recipe) as [Decoded SourceRecipe].
  destruct (gps_source_recipe_sound _ _ _ _ _ SourceRecipe)
    as [Described [Ids [Dims [SourceChecked [APosition [BPosition [CPosition [RowsPosition [CountPosition
      [Views [RowsAt CountAt]]]]]]]]]]].
  set (syntax:=gpr_syntax recipe) in *;set (ids:=gpr_ids recipe) in *;
    set (d:=gpr_dims recipe) in *;set (positions:=gpr_positions recipe) in *.
  pose proof (gps_source_checkb_sound _ _ _ SourceChecked) as Facts.
  pose proof (gpf_columns_positive _ _ _ Facts) as ColumnsPositive.
  unfold gm_views_checkb in Views;repeat rewrite Bool.andb_true_iff in Views.
  destruct Views as [[[AView BView] OutputView] ReadViews].
  unfold gps_origin_matchesb in Matches.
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
  set (parameters:=decoded_function_parameters (gpr_decoded recipe)) in *.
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
  assert (GsIs:gs=gps_machine_shape d (Z.to_nat (rows_upper-1))) by exact ShapeIs.
  assert (Sizes:gps_source_sizes d rows kact).
  { unfold gps_source_sizes;pose proof (wp_sizes_from_gate gs rows_upper count_upper rows kact SizeBound
      ltac:(lia) ltac:(lia)) as S;rewrite GsIs in S;
      cbn [gps_machine_shape gps_pitch gps_columns gps_a_lo gps_b_lo gps_batch_rows gps_batch_stride] in S;lia. }
  set (N:=Z.of_nat (gpd_columns d)) in *.
  destruct (gps_source_kernel_bytes syntax ids d parameters (gpos_c positions) cfg context Facts OutputView ReadViews
    (ex_intro _ out_type ViewAt) (argument_environment arguments) (session_schema _ session) values entries output_view aview bview
    rows kact budget [] final Contract Flag ParameterEnvironment Output ContextChecked Ha Hb RowsKnown ltac:(lia)
    CountKnown ltac:(lia) Sizes Run)
    as [_ [allocation [Present Bytes]]].
  set (n:=Z.to_nat rows);set (k:=Z.to_nat kact).
  assert (Seq:Z.to_nat (rows*N)=(n*gpd_columns d)%nat) by (unfold n,N;lia).
  fold N in Bytes;rewrite Seq in Bytes.
  assert (Columns:gps_columns gs=gpd_columns d) by (rewrite GsIs;reflexivity).
  assert (SourceWord:forall index,gps_source_word d cfg context memory aview bview kact index=
    gps_bchain gs (tc_view_words cfg context memory aview) (tc_view_words cfg context memory bview) k
      (index/gps_columns gs) (index mod gps_columns gs)).
  { intros index;rewrite Columns,GsIs.
    replace kact with (Z.of_nat k) by (unfold k;lia);apply gps_source_word_value;exact ColumnsPositive. }
  exists n,k,output_view,aview,bview,allocation,final.
  split;[exact Execute|split;[exact Present|]].
  cbv zeta.
  split.
  - (* the source bytes *)
    rewrite Columns.
    erewrite gt_reference_cells_ext;[exact Bytes|].
    intros index _;unfold gps_source_payload;rewrite SourceWord,Columns;reflexivity.
  - (* the machine *)
    intros Rows.
    assert (Valid:forall view,tc_words_valid (tc_view_words cfg context memory view))
      by (intros view i;apply tc_load_word_valid).
    assert (Pitch:(k<=gps_pitch gs)%nat) by (unfold k;lia).
    exact (wps_caller_machine_at params Admissible native gs grid _ _ n k Conforming
      ltac:(rewrite Columns;exact ColumnsPositive) Pitch PitchLimit (Valid aview) (Valid bview) Rows BatchRows).
Qed.

Theorem source_api_presplit_tf32_wgmma_refinement_documented : forall target (session:source_session target) bits sites source
  function plan values entries native,
  h100_wgmma_tf32_documented_conformance native ->
  let original:=source_api_native_origin target session in
  wp_native_plan_of (Some original) bits
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  let gs:=wpp_shape plan in let grid:=wpp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows kact output_view aview bview allocation final,
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  let A:=tc_view_words cfg context memory aview in let B:=tc_view_words cfg context memory bview in
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun index=>encode_integer (config_byte_order cfg) Store32
      (gps_bchain gs A B kact (index/gps_columns gs) (index mod gps_columns gs))) (seq 0 (rows*gps_columns gs))
      (allocation_cells allocation))) /\
  ((0<rows)%nat ->
    let s:=wpl_shape gs rows kact in let pad:=wgg_pad kact in
    wsp_shape_validb s=true /\
    (forall base tile,wpl_base_validb base=true -> wg_plan_validb (wsp_shape s) (wpl_plan s grid base) tile=true) /\
    (forall base tile,(0<=base)%Z -> (base mod 1024=0)%Z -> (wpl_batch gs s tile<gps_batches gs)%nat ->
      wpm_guardb (wpl_fast kact) s (wps_xa gs A pad) (wps_xb gs (gps_b_at gs B (wg_tile_row s tile)) pad) tile=true ->
      wg_staged (wsp_shape s) (wpl_plan s grid base) (wx_a s (wps_xa gs A pad))
        (wx_b s (wps_xb gs (gps_b_at gs B (wg_tile_row s tile)) pad)) tile
        (wpl_image_a gs A pad s grid base tile) (wpl_bimage_b gs B pad s grid base tile)) /\
    (forall base actions state,
      wpm_brun native (wpl_fast kact) s (wpl_plan s grid base) grid (wps_xa gs A pad)
        (fun row=>wps_xb gs (gps_b_at gs B row) pad) actions wg_initial state ->
      wps_boutputs_related wgmma_tf32_documented_parameters s gs A B pad kact state)).
Proof. exact (source_api_presplit_tf32_wgmma_refinement_at _ wgmma_documented_split_admissible). Qed.
