(** * The pre-split TF32 [wgmma] GEMM over the caller's operands (#798, part D; part of #594 and #598).
    numerics/output/WgmmaPresplitNativeRefinement.v relates every word the
    native pre-split kernel publishes to the declared pre-split chain
    [gps_chain] over its two workspaces [WA] and [WB]. This file composes it
    with the pre-split stage. For every split GEMM shape [gc] the pre-split
    shape stands for ([gpc_matches]: A row-major with pitch [K] or transposed
    with pitch [M], B in TN or NN storage, workspace pitch [Kp = 16 * ceil(K / 16)] and lo planes after
    [M] and [N] rows), and every caller [A] and [B] of valid FP32 words whose
    pre-split words the workspaces hold ([presplit_written],
    spec/machine/PresplitStage.v), with [kact <= K] and [rows <= M]:
    - the source writes, at every active output, the split-TF32 chain
      [gt_chain gc A B kact] of today's split GEMM source (the pre-split chain
      over the workspaces equals it: [gps_chain_presplit]);
    - every word a run of the pre-split machine publishes is that word, or both
      are finite and within [wsg_output_budget] FP32 units of each other
      ([wsg_outputs_related]): the budget of the split-TF32 [wgmma] kernels,
      which the pre-split budget [wx_output_budget] equals ([wpc_budget]).

    The device premise [wgmma_tf32_numerical_conformance params] is the only
    hypothesis on the device; the [_documented] theorem instantiates it at the
    documented-derived H100 parameters. That the exact pre-split stage writes
    [presplit_words] is a premise here: it is checked word for word by
    test/compiler/test_tf32_wgmma_presplit_api.py, not proved. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR RuntimeStructured NormalizedDeclarations NormalizedStructured
 ExecutionOutcome StaticTypes RuntimeTypes.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory KernelArguments Memref MemoryEquivalence I32Subgroup
 LaunchContext SerialInvocation.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm WgmmaTf32Contraction WgmmaSplitTf32Contraction
 WgmmaExpandedTf32Contraction WgmmaWideContraction PresplitTf32Gemm WgmmaPresplitContraction PresplitStage.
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
From Kcert.Analyses.numerics Require Import WgmmaSplitNumerics WgmmaGemmNumerics WgmmaPresplitNumerics WgmmaPresplitCaller.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan.
From Kcert.Emit Require Import WgmmaTf32GemmPrinter WgmmaWideGemmPrinter WgmmaPresplitGemmPrinter ContractBoundsPrinter SubgroupNativeAdmission.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi
 SourceSubgroupAdmission SourceWarpFoldAdmission.
From Kcert.Core Require Import OrderedTileGemmRefinement.
From Kcert.Numerics.output Require Import WgmmaPresplitNativeRefinement.
Import ListNotations.

Theorem source_api_presplit_tf32_wgmma_caller_at : forall params,wsp_profile_admissible params ->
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
  let WA:=tc_view_words cfg context memory aview in let WB:=tc_view_words cfg context memory bview in
  forall gc alayout layout M K (A B:nat->Z),
  gpc_matches gc gs alayout layout M K -> tc_words_valid A -> tc_words_valid B ->
  presplit_written alayout M K A WA -> presplit_written layout (gps_columns gs) K B WB ->
  (kact<=K)%nat -> (rows<=M)%nat ->
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun index=>encode_integer (config_byte_order cfg) Store32
      (gt_chain gc A B kact (index/gps_columns gs) (index mod gps_columns gs))) (seq 0 (rows*gps_columns gs))
      (allocation_cells allocation))) /\
  ((0<rows)%nat ->
    let s:=wpl_shape gs rows kact in let pad:=wgg_pad kact in
    forall base actions state,
    wpm_run native (wpl_fast kact) s (wpl_plan s grid base) grid (wps_xa gs WA pad) (wps_xb gs WB pad) actions wg_initial state ->
    wsg_outputs_related params gc A B rows kact state).
Proof.
  intros params Admissible target session bits sites source function plan values entries native Conforming original Selected BoundPlan Input
    gs grid cfg context memory.
  destruct (source_api_presplit_tf32_wgmma_refinement_at params Admissible target session bits sites source function plan values entries
    native Conforming Selected BoundPlan Input) as [rows [kact [output_view [aview [bview [allocation [final [Execute [Present Rest]]]]]]]]].
  cbv zeta in Rest;destruct Rest as [Bytes Machine].
  exists rows,kact,output_view,aview,bview,allocation,final;split;[exact Execute|split;[exact Present|]].
  cbv zeta;intros gc alayout layout M K A B Match Av Bv Wa Wb Kact Rows;split.
  - (* the source bytes *)
    erewrite gt_reference_cells_ext;[exact Bytes|].
    intros index In;apply in_seq in In;cbv beta;unfold gs in *.
    assert (Columns:(0<gps_columns (wpp_shape plan))%nat) by (destruct (gps_columns (wpp_shape plan));lia).
    rewrite (gps_bchain_unbatched _ _ _ _ _ _ (gpc_shape_unbatched _ _ _ _ _ _ Match)).
    rewrite (gps_chain_presplit gc gs alayout layout M K A B _ _ kact _ _ Match Av Bv Wa Wb Kact);[reflexivity| |].
    + apply Nat.Div0.div_lt_upper_bound;pose proof (Nat.mul_le_mono_r _ _ (gps_columns (wpp_shape plan)) Rows);lia.
    + apply Nat.mod_upper_bound;unfold gs;lia.
  - (* the machine *)
    intros Positive base actions state Run.
    destruct (Machine Positive) as [_ [_ [_ Related]]].
    exact (wpc_outputs_caller params gc gs alayout layout M K A B _ _ rows kact state Match Av Bv Wa Wb Kact Rows
      (wps_boutputs_unbatched _ _ _ _ _ _ _ _ (gpc_shape_unbatched _ _ _ _ _ _ Match)
        (Related base actions state (wpm_brun_unbatched _ _ _ _ _ _ _ _ _ _ _ _ (gpc_shape_unbatched _ _ _ _ _ _ Match) Run)))).
Qed.

Theorem source_api_presplit_tf32_wgmma_caller_documented : forall target (session:source_session target) bits sites source function plan values entries native,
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
  let WA:=tc_view_words cfg context memory aview in let WB:=tc_view_words cfg context memory bview in
  forall gc alayout layout M K (A B:nat->Z),
  gpc_matches gc gs alayout layout M K -> tc_words_valid A -> tc_words_valid B ->
  presplit_written alayout M K A WA -> presplit_written layout (gps_columns gs) K B WB ->
  (kact<=K)%nat -> (rows<=M)%nat ->
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun index=>encode_integer (config_byte_order cfg) Store32
      (gt_chain gc A B kact (index/gps_columns gs) (index mod gps_columns gs))) (seq 0 (rows*gps_columns gs))
      (allocation_cells allocation))) /\
  ((0<rows)%nat ->
    let s:=wpl_shape gs rows kact in let pad:=wgg_pad kact in
    forall base actions state,
    wpm_run native (wpl_fast kact) s (wpl_plan s grid base) grid (wps_xa gs WA pad) (wps_xb gs WB pad) actions wg_initial state ->
    wsg_outputs_related wgmma_tf32_documented_parameters gc A B rows kact state).
Proof. exact (source_api_presplit_tf32_wgmma_caller_at _ wgmma_documented_split_admissible). Qed.

(** ** Leading zero terms (L1 #8)
    For any [K] the pipeline sets [L = (-K) mod 4]: the stage writes the
    operands with [L] leading [+0] terms ([presplit_lead]) and the GEMM is the
    pre-split GEMM of [K + L] terms ([gc'], [gpc_matches] at [K + L]), run over
    [kact = L + k] terms for the caller's [k <= K], so that its fast path
    ([kact mod 4 = 0]) applies at [k = K]. The source writes the split chain
    over the caller's [A] and [B] and [k] terms, word for word
    ([gps_chain_presplit_lead]); every word a run publishes is that word, or
    both are finite and within the split budget of the [kact]-term GEMM over
    the padded operands ([wpc_outputs_caller_lead]). *)
Theorem source_api_presplit_tf32_wgmma_caller_lead_at : forall params,wsp_profile_admissible params ->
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
  let WA:=tc_view_words cfg context memory aview in let WB:=tc_view_words cfg context memory bview in
  forall gc gc' alayout layout M K L k (A B:nat->Z),
  gpc_operands gc alayout layout M K -> gpc_matches gc' gs alayout layout M (K+L) -> gt_columns gc=gps_columns gs ->
  tc_words_valid A -> tc_words_valid B ->
  presplit_written alayout M (K+L) (presplit_lead alayout M K L A) WA ->
  presplit_written layout (gps_columns gs) (K+L) (presplit_lead layout (gps_columns gs) K L B) WB ->
  kact=(L+k)%nat -> (k<=K)%nat -> (rows<=M)%nat ->
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun index=>encode_integer (config_byte_order cfg) Store32
      (gt_chain gc A B k (index/gps_columns gs) (index mod gps_columns gs))) (seq 0 (rows*gps_columns gs))
      (allocation_cells allocation))) /\
  ((0<rows)%nat ->
    let s:=wpl_shape gs rows kact in let pad:=wgg_pad kact in
    forall base actions state,
    wpm_run native (wpl_fast kact) s (wpl_plan s grid base) grid (wps_xa gs WA pad) (wps_xb gs WB pad) actions wg_initial state ->
    forall index word,In (index,word) (wg_log state) ->
    exists row col,(row<rows)%nat /\ (col<gps_columns gs)%nat /\ index=(row*gps_columns gs+col)%nat /\
      tc_output_related (wsg_output_budget params gc' (presplit_lead alayout M K L A)
        (presplit_lead layout (gps_columns gs) K L B) kact row col) (gt_chain gc A B k row col) word).
Proof.
  intros params Admissible target session bits sites source function plan values entries native Conforming original Selected BoundPlan Input
    gs grid cfg context memory.
  destruct (source_api_presplit_tf32_wgmma_refinement_at params Admissible target session bits sites source function plan values entries
    native Conforming Selected BoundPlan Input) as [rows [kact [output_view [aview [bview [allocation [final [Execute [Present Rest]]]]]]]]].
  cbv zeta in Rest;destruct Rest as [Bytes Machine].
  exists rows,kact,output_view,aview,bview,allocation,final;split;[exact Execute|split;[exact Present|]].
  cbv zeta;intros gc gc' alayout layout M K L k A B Ops Match Cs Av Bv Wa Wb Kact Kk Rows;subst kact;split.
  - (* the source bytes *)
    erewrite gt_reference_cells_ext;[exact Bytes|].
    intros index In;apply in_seq in In;cbv beta;unfold gs in *.
    assert (Columns:(0<gps_columns (wpp_shape plan))%nat) by (destruct (gps_columns (wpp_shape plan));lia).
    rewrite (gps_bchain_unbatched _ _ _ _ _ _ (gpc_shape_unbatched _ _ _ _ _ _ Match)).
    rewrite (gps_chain_presplit_lead gc gc' gs alayout layout M K L A B _ _ k _ _ Ops Match Cs Av Bv Wa Wb Kk);[reflexivity| |].
    + apply Nat.Div0.div_lt_upper_bound;pose proof (Nat.mul_le_mono_r _ _ (gps_columns (wpp_shape plan)) Rows);lia.
    + apply Nat.mod_upper_bound;unfold gs;lia.
  - (* the machine *)
    intros Positive base actions state Run.
    destruct (Machine Positive) as [_ [_ [_ Related]]].
    exact (wpc_outputs_caller_lead params gc gc' gs alayout layout M K L A B _ _ rows k state Ops Match Cs Av Bv Wa Wb Kk Rows
      (wps_boutputs_unbatched _ _ _ _ _ _ _ _ (gpc_shape_unbatched _ _ _ _ _ _ Match)
        (Related base actions state (wpm_brun_unbatched _ _ _ _ _ _ _ _ _ _ _ _ (gpc_shape_unbatched _ _ _ _ _ _ Match) Run)))).
Qed.

(** ** Batched GEMMs (L1 #3)
    A batched split GEMM [gc] of [batches] batches of [M] rows ([gpc_boperands],
    analyses/numerics/WgmmaPresplitCaller.v) whose pre-split stages write W_A
    over the [batches * M] flattened rows and W_B over the [batches * N] rows
    of all the batches' columns, with [L] leading zero terms, and the batched
    pre-split GEMM of [K + L] terms ([gpc_bmatches gc' gs]: [M] rows per
    batch, [N * Kp] W_B words per batch): the source writes the split chain of
    each output over its batch's A and B, word for word
    ([gps_bchain_presplit_lead]), and every word a batched run publishes (each
    tile staged at the W_B words of its rows' batch, [wpm_brun]) is that word,
    or both are finite and within the split budget of the [(L + k)]-term GEMM
    over the padded operands ([wpc_boutputs_caller_lead]). *)
Theorem source_api_presplit_tf32_wgmma_caller_batched_at : forall params,wsp_profile_admissible params ->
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
  let WA:=tc_view_words cfg context memory aview in let WB:=tc_view_words cfg context memory bview in
  forall gc gc' alayout layout M K L batches k (A B:nat->Z),
  gpc_boperands gc alayout layout M K batches -> gpc_bmatches gc' gs alayout layout M (K+L) batches ->
  gt_columns gc=gps_columns gs -> tc_words_valid A -> tc_words_valid B ->
  presplit_written alayout (batches*M) (K+L) (presplit_lead alayout (batches*M) K L A) WA ->
  presplit_written layout (batches*gps_columns gs) (K+L) (presplit_lead layout (batches*gps_columns gs) K L B) WB ->
  kact=(L+k)%nat -> (k<=K)%nat -> (rows<=batches*M)%nat ->
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun index=>encode_integer (config_byte_order cfg) Store32
      (gt_chain gc A B k (index/gps_columns gs) (index mod gps_columns gs))) (seq 0 (rows*gps_columns gs))
      (allocation_cells allocation))) /\
  ((0<rows)%nat ->
    let s:=wpl_shape gs rows kact in let pad:=wgg_pad kact in
    forall base actions state,
    wpm_brun native (wpl_fast kact) s (wpl_plan s grid base) grid (wps_xa gs WA pad)
      (fun row=>wps_xb gs (gps_b_at gs WB row) pad) actions wg_initial state ->
    forall index word,In (index,word) (wg_log state) ->
    exists row col,(row<rows)%nat /\ (col<gps_columns gs)%nat /\ index=(row*gps_columns gs+col)%nat /\
      tc_output_related (wsg_output_budget params gc' (presplit_lead alayout (batches*M) K L A)
        (presplit_lead layout (batches*gps_columns gs) K L B) kact row col) (gt_chain gc A B k row col) word).
Proof.
  intros params Admissible target session bits sites source function plan values entries native Conforming original Selected BoundPlan Input
    gs grid cfg context memory.
  destruct (source_api_presplit_tf32_wgmma_refinement_at params Admissible target session bits sites source function plan values entries
    native Conforming Selected BoundPlan Input) as [rows [kact [output_view [aview [bview [allocation [final [Execute [Present Rest]]]]]]]]].
  cbv zeta in Rest;destruct Rest as [Bytes Machine].
  exists rows,kact,output_view,aview,bview,allocation,final;split;[exact Execute|split;[exact Present|]].
  cbv zeta;intros gc gc' alayout layout M K L batches k A B Ops Match Cs Av Bv Wa Wb Kact Kk Rows;subst kact;split.
  - (* the source bytes *)
    erewrite gt_reference_cells_ext;[exact Bytes|].
    intros index In;apply in_seq in In;cbv beta;unfold gs in *.
    assert (Columns:(0<gps_columns (wpp_shape plan))%nat) by (destruct (gps_columns (wpp_shape plan));lia).
    rewrite (gps_bchain_presplit_lead gc gc' gs alayout layout M K L batches A B _ _ k _ _ Ops Match Cs Av Bv Wa Wb Kk);
      [reflexivity| |].
    + apply Nat.Div0.div_lt_upper_bound;pose proof (Nat.mul_le_mono_r _ _ (gps_columns (wpp_shape plan)) Rows);nia.
    + apply Nat.mod_upper_bound;unfold gs;lia.
  - (* the machine *)
    intros Positive base actions state Run.
    destruct (Machine Positive) as [_ [_ [_ Related]]].
    exact (wpc_boutputs_caller_lead params gc gc' gs alayout layout M K L batches A B _ _ rows k state Ops Match Cs Av Bv
      Wa Wb Kk Rows (Related base actions state Run)).
Qed.
