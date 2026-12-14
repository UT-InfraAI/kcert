(** * The split-K pre-split TF32 [wgmma] partial stage over the caller's operands (L1 #6).

    The batched pre-split GEMM (numerics/output/WgmmaPresplitNativeRefinement.v) as the partial stage of the
    split-K pipeline bench/problems/kernelbench_split_tf32/presplit_splitk.py: [S] slices of [M] rows, the
    workspaces written by the exact stages [ak] (A, the reindexed operand [wsk_a_view]) and [bnn] (B, a slice per
    batch). For every A100 split-K partial shape [gc] ([wsk_operands]: A row-major [M, K] read at
    [(r/M)*Ks + (r mod M)*K + k], B row-major and batched by slices) the GEMM matches through
    [wsk_rows_shape], and every caller [A] and [B] whose pre-split words the workspaces hold, with [kact <= Ks] and
    [rows <= S*M]:
    - the source writes, at every active output [q*M + i, c], the A100 partial's chain [gt_chain gc A B kact],
      which is the split chain over the K sub-range [q*Ks, q*Ks + kact) of A's row [i] and B's column [c]
      ([wsk_slice_terms]);
    - every word a run of the batched pre-split machine publishes is that word, or both are finite and within
      [wsg_output_budget] FP32 units of each other ([wsk_outputs_caller]).

    So the stage relation the pipeline checker composes for this stage ([Tf32PipelineStage.wp_mixed_stage_sound],
    the pre-split chain over W_A and W_B) is, over the exact stages' words, the slice relation of the A100
    split-K partial stage over the same K sub-ranges; the reduce that follows is exact. The device premise
    [wgmma_tf32_numerical_conformance params] is the only hypothesis on the device; that the exact stages write
    [presplit_words] is a premise, checked word for word by test/compiler/test_tf32_wgmma_presplit_splitk_api.py
    (as for the other layouts, WgmmaPresplitCallerRefinement.v). *)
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
From Kcert.Analyses.numerics Require Import WgmmaSplitNumerics WgmmaGemmNumerics WgmmaPresplitNumerics WgmmaPresplitCaller
 WgmmaPresplitSplitK.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan.
From Kcert.Emit Require Import WgmmaTf32GemmPrinter WgmmaWideGemmPrinter WgmmaPresplitGemmPrinter ContractBoundsPrinter SubgroupNativeAdmission.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi
 SourceSubgroupAdmission SourceWarpFoldAdmission.
From Kcert.Core Require Import OrderedTileGemmRefinement.
From Kcert.Numerics.output Require Import WgmmaPresplitNativeRefinement.
Import ListNotations.

Theorem source_api_presplit_tf32_wgmma_splitk_at : forall params,wsp_profile_admissible params ->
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
  forall gc M K Ks S (A B:nat->Z),
  wsk_operands gc M K Ks ->
  gpc_bmatches (wsk_rows_shape gc Ks) gs PresplitRows (PresplitBatchColumns (gt_columns gc)) M Ks S ->
  tc_words_valid A -> tc_words_valid B ->
  presplit_written PresplitRows (S*M) Ks (wsk_a_view M K Ks A) WA ->
  presplit_written (PresplitBatchColumns (gt_columns gc)) (S*gps_columns gs) Ks B WB ->
  (kact<=Ks)%nat -> (rows<=S*M)%nat ->
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun index=>encode_integer (config_byte_order cfg) Store32
      (gt_chain gc A B kact (index/gps_columns gs) (index mod gps_columns gs))) (seq 0 (rows*gps_columns gs))
      (allocation_cells allocation))) /\
  ((0<rows)%nat ->
    let s:=wpl_shape gs rows kact in let pad:=wgg_pad kact in
    forall base actions state,
    wpm_brun native (wpl_fast kact) s (wpl_plan s grid base) grid (wps_xa gs WA pad)
      (fun row=>wps_xb gs (gps_b_at gs WB row) pad) actions wg_initial state ->
    forall index word,In (index,word) (wg_log state) ->
    exists row col,(row<rows)%nat /\ (col<gps_columns gs)%nat /\ index=(row*gps_columns gs+col)%nat /\
      tc_output_related (wsg_output_budget params gc A B kact row col) (gt_chain gc A B kact row col) word).
Proof.
  intros params Admissible target session bits sites source function plan values entries native Conforming original Selected BoundPlan Input
    gs grid cfg context memory.
  destruct (source_api_presplit_tf32_wgmma_refinement_at params Admissible target session bits sites source function plan values entries
    native Conforming Selected BoundPlan Input) as [rows [kact [output_view [aview [bview [allocation [final [Execute [Present Rest]]]]]]]]].
  cbv zeta in Rest;destruct Rest as [Bytes Machine].
  exists rows,kact,output_view,aview,bview,allocation,final;split;[exact Execute|split;[exact Present|]].
  cbv zeta;intros gc M K Ks S A B Ops Match Av Bv Wa Wb Kk Rows;split.
  - (* the source bytes *)
    erewrite gt_reference_cells_ext;[exact Bytes|].
    intros index In;apply in_seq in In;cbv beta;unfold gs in *.
    assert (Columns:(0<gps_columns (wpp_shape plan))%nat) by (destruct (gps_columns (wpp_shape plan));lia).
    rewrite (wsk_bchain_presplit gc gs M K Ks S A B _ _ kact _ _ Ops Match Av Bv Wa Wb Kk);[reflexivity| |].
    + apply Nat.Div0.div_lt_upper_bound;pose proof (Nat.mul_le_mono_r _ _ (gps_columns (wpp_shape plan)) Rows);nia.
    + apply Nat.mod_upper_bound;unfold gs;lia.
  - (* the machine *)
    intros Positive base actions state Run.
    destruct (Machine Positive) as [_ [_ [_ Related]]].
    exact (wsk_outputs_caller params gc gs M K Ks S A B _ _ rows kact state Ops Match Av Bv Wa Wb Kk Rows
      (Related base actions state Run)).
Qed.

(** At the documented-derived H100 parameters. *)
Theorem source_api_presplit_tf32_wgmma_splitk_documented : forall target (session:source_session target) bits sites source function plan values entries native,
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
  forall gc M K Ks S (A B:nat->Z),
  wsk_operands gc M K Ks ->
  gpc_bmatches (wsk_rows_shape gc Ks) gs PresplitRows (PresplitBatchColumns (gt_columns gc)) M Ks S ->
  tc_words_valid A -> tc_words_valid B ->
  presplit_written PresplitRows (S*M) Ks (wsk_a_view M K Ks A) WA ->
  presplit_written (PresplitBatchColumns (gt_columns gc)) (S*gps_columns gs) Ks B WB ->
  (kact<=Ks)%nat -> (rows<=S*M)%nat ->
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun index=>encode_integer (config_byte_order cfg) Store32
      (gt_chain gc A B kact (index/gps_columns gs) (index mod gps_columns gs))) (seq 0 (rows*gps_columns gs))
      (allocation_cells allocation))) /\
  ((0<rows)%nat ->
    let s:=wpl_shape gs rows kact in let pad:=wgg_pad kact in
    forall base actions state,
    wpm_brun native (wpl_fast kact) s (wpl_plan s grid base) grid (wps_xa gs WA pad)
      (fun row=>wps_xb gs (gps_b_at gs WB row) pad) actions wg_initial state ->
    forall index word,In (index,word) (wg_log state) ->
    exists row col,(row<rows)%nat /\ (col<gps_columns gs)%nat /\ index=(row*gps_columns gs+col)%nat /\
      tc_output_related (wsg_output_budget wgmma_tf32_documented_parameters gc A B kact row col)
        (gt_chain gc A B kact row col) word).
Proof. exact (source_api_presplit_tf32_wgmma_splitk_at _ wgmma_documented_split_admissible). Qed.
