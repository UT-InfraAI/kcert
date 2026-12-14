(** * The pre-split TF32 [wgmma] GEMM kernel with a general scalar epilogue refines the source (#1013).

    [source_api_presplit_tf32_wgmma_epilogue_refinement_views_at]: for every caller accepted by the original contract,
    the source run writes, at every active output, the epilogue's word ([gpe_recipe_word], the source's epilogue
    instructions with the IR's semantics) of the declared pre-split chain [gps_bchain] of that output, and nothing
    else; and, with at least one active row, the machine facts of the plain pre-split kernel hold for the plan of the
    projection: valid shape and descriptors, staged images under the fast-path guard, and every word a run of the
    pre-split machine (spec/machine/WgmmaPresplitContraction.v) publishes is at an active output and is the chain word
    or within [wx_output_budget] of it, under the [wgmma] device premise at an admissible profile. The native kernel
    (emit/WgmmaPresplitEpiloguePrinter.v) publishes, for each such word, the source's epilogue applied to it; the store
    correspondence is the existing native printer boundary, as for the plain pre-split kernel.

    This is the source half of the convolution epilogue refinement (WgmmaConvEpilogueRefinement.v, with the
    pre-split source kernel of analyses/ordered_gemm/GemmPresplitEpilogueKernel.v) paired with the machine half of
    [Tf32PipelineStage.source_api_presplit_tf32_wgmma_refinement_views_at] ([wps_caller_machine_at]). The [wgmma]
    kernel checks its own guard, so no value premise enters; the device premise is a hypothesis, never an axiom. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR RuntimeStructured NormalizedDeclarations NormalizedStructured
 ExecutionOutcome StaticTypes RuntimeTypes FloatingBits.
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
From Kcert.Analyses.tf32conv Require Import Tf32ConvEpilogueTemplate Tf32ConvEpilogueEvent.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry GemmSourceTemplate GemmSourceFacts
 GemmSourceKernel GemmSourceValues GemmRecipe GemmPresplitTemplate GemmPresplitKernel GemmPresplitRecipe
 GemmPresplitEpilogueTemplate GemmPresplitEpilogueKernel.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue ScalarEpilogueWord.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics.
From Kcert.Analyses.wgmma Require Import WgmmaLayout WgmmaTf32Output WgmmaGemmPlan WgmmaSplitOutput WgmmaWidePlan
 WgmmaPresplitWords WgmmaPresplitPlan.
From Kcert.Analyses.numerics Require Import WgmmaSplitNumerics WgmmaGemmNumerics WgmmaPresplitNumerics.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan.
From Kcert.Emit Require Import WgmmaTf32GemmPrinter WgmmaWideGemmPrinter WgmmaPresplitGemmPrinter WgmmaPresplitEpiloguePrinter ContractBoundsPrinter SubgroupNativeAdmission.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi
 SourceSubgroupAdmission SourceWarpFoldAdmission.
From Kcert.Core Require Import OrderedTileGemmRefinement.
From Kcert.Numerics.output Require Import WgmmaPresplitNativeRefinement Tf32RowConvEpilogueRefinement.
Import ListNotations.

(** The epilogue's word at output [idx = r*N + c] of a chain word [w]. *)
Definition gpe_epilogue_word hw syntax (columns:nat) epilogue (load:nat->nat->option Z) (idx:nat) (w:Z) : Z :=
  let n:=Z.of_nat columns in let r:=Z.of_nat idx/n in let c:=Z.of_nat idx mod n in
  ep_word hw (wf_root syntax) epilogue (gpe_dot syntax) (gpe_fixed_values syntax r c) idx load w.

(** The epilogue word of a checked recipe on the caller's memory: the epilogue's loads read the caller's views at
    the recipe's positions ([tge_values_load]). *)
Definition gpe_recipe_word cfg context memory values (recipe:gpe_recipe) :=
  gpe_epilogue_word (config_hardware cfg) (gpr_syntax (gper_gemm recipe)) (gpd_columns (gpr_dims (gper_gemm recipe)))
    (gper_epilogue recipe) (tge_values_load cfg context memory values (gper_views recipe)).

Local Strategy opaque [Kcert.Spec.ir.AccumulationBudget.accumulation_error_budget].
Theorem source_api_presplit_tf32_wgmma_epilogue_refinement_views_at : forall params,wsp_profile_admissible params ->
  forall target (session:source_session target) bits sites source function plan values entries native,
  wgmma_tf32_numerical_conformance params native ->
  let original:=source_api_native_origin target session in
  wpe_native_plan_of (Some original) bits
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  forall erecipe,gpe_check_recipe function=Some erecipe ->
  let given:=gper_gemm erecipe in
  let gs:=wpp_shape (wpep_gemm plan) in let grid:=wpp_grid (wpep_gemm plan) in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  let word:=gpe_recipe_word cfg context memory values erecipe in
  exists rows kact output_view aview bview allocation final,
  nth_error values (gpos_rows (gpr_positions given))=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  nth_error values (gpos_count (gpr_positions given))=Some (ScalarBinding (Bits Index (Z.of_nat kact))) /\
  argument_view values (gpos_a (gpr_positions given))=Some aview /\
  argument_view values (gpos_b (gpr_positions given))=Some bview /\
  argument_view values (gpos_c (gpr_positions given))=Some output_view /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  let A:=tc_view_words cfg context memory aview in let B:=tc_view_words cfg context memory bview in
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun index=>encode_integer (config_byte_order cfg) Store32
      (word index (gps_bchain gs A B kact (index/gps_columns gs) (index mod gps_columns gs)))) (seq 0 (rows*gps_columns gs))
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
  intros params Admissible target session bits sites source function plan values entries native Conforming original Selected
    BoundPlan Input erecipe Given given gs grid cfg context memory word.
  destruct (wpe_native_plan_requires_recipe _ _ _ _ _ _ Selected)
    as [actual [found [Origin [Bits [Split [Found [Matches [Flag [EpilogueIs
      [block [gridz [a_extent [b_extent [c_extent [rows_upper [count_upper [Dimensions [AExtent [BExtent [CExtent
      [RowsSite [CountSite [ShapeIs [Block [GridPositive [GridIs Gate]]]]]]]]]]]]]]]]]]]]]]]]]].
  injection Origin as <-.
  rewrite Given in Found;injection Found as Same;subst found;rename Given into ERecipe.
  set (recipe:=gper_gemm erecipe) in *.
  fold gs in ShapeIs,Gate.
  destruct (wp_gate_facts _ _ _ Gate) as [CountPitch [PitchLimit [SizeBound BatchRows]]].
  destruct (gpe_check_recipe_sound _ _ ERecipe) as [Decoded SourceRecipe].
  fold recipe in Decoded,SourceRecipe.
  destruct (gpe_source_recipe_sound _ _ _ _ _ _ _ SourceRecipe)
    as [Described [Ids [Dims [Epilogue [SourceChecked [APosition [BPosition [CPosition [RowsPosition [CountPosition
      [ViewPositions [Views [TailViewsChecked [RowsAt CountAt]]]]]]]]]]]]]].
  set (syntax:=gpr_syntax recipe) in *;set (ids:=gpr_ids recipe) in *;
    set (d:=gpr_dims recipe) in *;set (positions:=gpr_positions recipe) in *.
  set (epilogue:=gper_epilogue erecipe) in *.
  pose proof (gpe_source_checkb_sound _ _ _ _ Epilogue SourceChecked) as Facts.
  pose proof (GF_columns_positive _ _ _ _ Facts) as ColumnsPositive.
  unfold gm_views_checkb in Views;repeat rewrite Bool.andb_true_iff in Views.
  destruct Views as [[[AView BView] OutputView] ReadViews].
  unfold tge_views_checkb in TailViewsChecked;apply Bool.andb_true_iff in TailViewsChecked as [TailViews TailRead].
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
  destruct (gpe_source_kernel_bytes syntax ids d parameters (gpos_c positions) cfg context epilogue Facts OutputView
    ReadViews (ex_intro _ out_type ViewAt) TailViews TailRead
    (argument_environment arguments) (session_schema _ session) values entries output_view aview bview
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
  assert (AArgument:argument_view values (gpos_a positions)=Some aview).
  { destruct (wf_position_from_sound _ _ _ _ APosition) as [_ [a_type AAt]];rewrite Nat.sub_0_r in AAt.
    destruct (ParameterEnvironment _ _ _ AAt) as [a_binding [AValue AKnown]].
    rewrite Ha in AKnown;injection AKnown as <-;unfold argument_view;rewrite AValue;reflexivity. }
  assert (BArgument:argument_view values (gpos_b positions)=Some bview).
  { destruct (wf_position_from_sound _ _ _ _ BPosition) as [_ [b_type BAt]];rewrite Nat.sub_0_r in BAt.
    destruct (ParameterEnvironment _ _ _ BAt) as [b_binding [BValue BKnown]].
    rewrite Hb in BKnown;injection BKnown as <-;unfold argument_view;rewrite BValue;reflexivity. }
  (* The epilogue's loads. *)
  assert (Loads:forall view m,In view (ep_tail_views epilogue) ->
    tge_event_load cfg context (argument_environment arguments) memory view m=
    tge_values_load cfg context memory values (gper_views erecipe) view m).
  { apply (tge_values_load_agree cfg context memory parameters values _ _ _ ParameterEnvironment ViewPositions).
    intros view InTail.
    assert (Fp32:subgroup_caller_fp32_viewb parameters view=true) by (exact (proj1 (forallb_forall _ _) TailViews view InTail)).
    destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment Fp32) as [descriptor [TailBound _]].
    exists descriptor;exact TailBound. }
  pose proof RowsValue as RowsArgument;replace rows with (Z.of_nat n) in RowsArgument by (unfold n;lia).
  pose proof CountValue as CountArgument;replace kact with (Z.of_nat k) in CountArgument by (unfold k;lia).
  exists n,k,output_view,aview,bview,allocation,final.
  split;[exact RowsArgument|split;[exact CountArgument|split;[exact AArgument|split;[exact BArgument|split;[exact Output|]]]]].
  split;[exact Execute|split;[exact Present|]].
  cbv zeta.
  split.
  - (* the source bytes *)
    rewrite Columns.
    erewrite gt_reference_cells_ext;[exact Bytes|].
    intros index _;unfold gpe_source_payload,gpe_source_word;f_equal.
    rewrite SourceWord,Columns.
    unfold word,gpe_recipe_word,gpe_epilogue_word;fold recipe syntax d epilogue N.
    rewrite (ep_word_load_ext _ _ _ _ _ _ _ _ _ Loads);reflexivity.
  - (* the machine *)
    intros Rows.
    assert (Valid:forall view,tc_words_valid (tc_view_words cfg context memory view))
      by (intros view i;apply tc_load_word_valid).
    assert (Pitch:(k<=gps_pitch gs)%nat) by (unfold k;lia).
    exact (wps_caller_machine_at params Admissible native gs grid _ _ n k Conforming
      ltac:(rewrite Columns;exact ColumnsPositive) Pitch PitchLimit (Valid aview) (Valid bview) Rows BatchRows).
Qed.
