(** The TF32 tensor-core stage of a mixed source pipeline (#417), and the
    soundness of the extracted mixed checker.

    [source_api_tf32_mma_refinement_views] is [source_api_tf32_mma_refinement]
    (Tf32MmaNativeRefinement.v) with the caller views fixed: the row count,
    input, weight and output views are the caller arguments at the recipe's
    positions. The pipeline stage needs them to identify the buffers the native
    kernel reads and publishes.

    [tc_mixed_stage] is the stage's declared semantics.
    - Result: a maximal run of the TF32 machine on the stage caller. Its
      observable memory is the caller memory with the first [rows*LOUT] words
      of the output view replaced by the published words. This is the
      publication of the machine model; staging and output stores are inside
      the external correspondence boundary of spec/machine/Tf32MmaContraction.v.
    - Relation ([tc_stage_relation]): the source outcome and the result agree
      everywhere except those output words, and each published word is equal
      to the source word or within [tc_output_budget] FP32 units of it. Both the
      source words and the budget are computed from the memory this stage
      read.

    [sg_mixed_stage] is the same declaration for a split-TF32 GEMM stage (#433):
    a maximal run of the split-TF32 machine, related to the source by
    [sg_output_budget] for every one of the first [rows*N] output words.

    [tg_mixed_stage] is the same declaration for a bias-free 2D/3D TF32
    convolution stage (#443): a maximal run of the convolution machine
    (spec/machine/Tf32ConvContraction.v), related to the source chain of every
    one of the first [rows*OP] outputs by [tg_output_budget].

    The device premises [a100_mma_tf32_numerical_conformance native] and
    [mma_tf32_native_responds native] are hypotheses of every theorem that
    needs them, never axioms.

    Every [mma.sync] budget stage is stated at every admissible TF32 m16n8k8
    profile too ([*_mixed_stage_sound_at], with the relations [*_stage_relation_at]
    over the profile budgets and the premises [mma_tf32_numerical_conformance params]
    and [mma_tf32_native_responds_at params]; the three-component split convolution
    also needs [sg_profile_admissible params]); the A100 theorems are their A100
    instances, checked by conversion. [source_mixed_pipeline_bound_check_sound_h100]
    composes them at the h100@v0 envelope (#577). *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia Classical_Prop.
From Kcert.Spec.machine Require Import SplitTf32Conv.
From Kcert.Analyses.numerics Require Import SplitTf32ConvNumerics SplitTf32ConvRuns SplitTf32ConvPublication.
From Kcert.Emit Require Import Tf32ConvPlan.
From Kcert.Core Require Import SplitTf32SourcePlan.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR RuntimeStructured NormalizedDeclarations NormalizedStructured ExecutionOutcome StaticTypes RuntimeTypes.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments Memref MemoryEquivalence I32Subgroup LaunchContext SerialInvocation.
From Kcert.Spec.machine Require Import Tf32MmaContraction.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.SourceAdmission base.NativeArgumentSeparation execution.IterationControl
 memory.NativeIndexBounds execution.StructuredEquality integer.SubgroupNativeOrigin integer.SubgroupCallerViews
 integer.I32SubgroupMemory.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized WarpFoldLaunch WarpFoldKernelBytes.
From Kcert.Analyses.tf32mma Require Import Tf32MmaChain Tf32MmaOutput Tf32MmaRuns Tf32SourceTemplate Tf32SourceFacts Tf32SourceKernel Tf32SourceValues Tf32MmaRecipe.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
From Kcert.Emit Require Import Tf32ConvPlan ContractBoundsPrinter SubgroupNativeAdmission.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi SourceSubgroupAdmission SourceWarpFoldAdmission.
From Kcert.Analyses.tf32conv Require Import WgmmaPhaseStoreRecipe.
From Kcert.Numerics.output Require Import WgmmaPhaseStoreSource WgmmaPhaseStoreRefinement.
From Kcert.Emit Require Import WgmmaPhaseStorePrinter.
Import ListNotations.

From Stdlib Require Import Bool.Bool Arith.PeanoNat.
From Kcert.Spec.machine Require Import ByteEncoding MemoryTotality Invocation NormalizedInvocation.
From Kcert.Spec.problem Require Import BaselineSource.
From Kcert.Spec.contract Require Import SourceGuarantee.
From Kcert.Analyses Require Import base.InitializationEvidence memory.InitializedCallerTransport.
From Kcert.Framework Require Import LaunchRefinement SourcePipeline SourceMixedPipeline.
From Kcert.Core Require Import Tf32NativeEmission MixedSourcePipeline.
From Kcert.Numerics.output Require Import Tf32MmaNativeRefinement.
From Kcert.Spec.machine Require Import OrderedTileGemm SplitTf32Gemm.
From Kcert.Analyses.ordered_gemm Require Import GemmRecipe.
From Kcert.Spec.machine Require Import Tf32MmaGemm Tf32MmaGemmUnguarded.
From Kcert.Analyses.split_tf32 Require Import Tf32MmaGemmRecipe Tf32MmaGemmOutput Tf32MmaGemmPremiseRange.
From Kcert.Analyses.numerics Require Import Tf32MmaGemmNumerics.
From Kcert.Analyses.plans Require Import Tf32MmaPlan.
From Kcert.Numerics.output Require Import Tf32MmaGemmNativeRefinement Tf32MmaGemmPremisedRefinement.
From Kcert.Analyses.ordered_gemm Require Import GemmEpilogueTemplate GemmEpilogueWord GemmEpilogueEvent.
From Kcert.Analyses.split_tf32 Require Import Tf32MmaGemmEpilogueRecipe.
From Kcert.Analyses.plans Require Import Tf32MmaPlan.
From Kcert.Numerics.output Require Import Tf32MmaGemmEpilogueNativeRefinement Tf32MmaGemmEpiloguePremisedRefinement.
From Kcert.Spec.machine Require Import Tf32MmaGemmPartials.
From Kcert.Analyses.split_tf32 Require Import Tf32MmaGemmPartialsRecipe.
From Kcert.Analyses.plans Require Import Tf32MmaGemmPartialsPlan.
From Kcert.Numerics.output Require Import Tf32MmaGemmPartialsRefinement.
From Stdlib Require Import FunctionalExtensionality.
From Kcert.Analyses.split_tf32 Require Import SplitTf32Recipe.
From Kcert.Analyses.numerics Require Import SplitTf32Numerics.
From Kcert.Analyses.plans Require Import Tf32MmaPlan.
From Kcert.Numerics.output Require Import SplitTf32NativeRefinement.
From Kcert.Spec.machine Require Import Tf32ConvContraction.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvFacts Tf32ConvShape Tf32ConvKernel Tf32ConvValues Tf32ConvRecipe Tf32ConvRuns.
From Kcert.Analyses.numerics Require Import Tf32ConvNumerics.
From Kcert.Emit Require Import Tf32ConvPlan.
From Kcert.Emit Require Import Tf32ConvPlan.
From Kcert.Numerics.output Require Import Tf32ConvNativeRefinement.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Spec.machine Require Import Tf32ConvUnguarded.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseEpilogueTemplate.
From Kcert.Analyses.plans Require Import Tf32PhaseConvPlan.
From Kcert.Numerics.output Require Import Tf32PhaseEpilogueNativeRefinement.
From Kcert.Analyses.tf32conv Require Import Tf32ConvDischarge.
From Kcert.Analyses.plans Require Import Tf32RowConvPlan.
From Kcert.Numerics.output Require Import Tf32RowConvRefinement.
From Kcert.Spec.machine Require Import Tf32ConvPacked.
From Kcert.Analyses.tf32conv Require Import Tf32ConvPackedRuns.
From Kcert.Analyses.numerics Require Import Tf32ConvPackedNumerics.
From Kcert.Spec.machine Require Import Tf32PhaseConvContraction.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseTemplate Tf32PhaseFacts Tf32PhaseShape Tf32PhaseBody Tf32PhaseKernel Tf32PhaseValues Tf32PhaseRecipe Tf32PhaseOutput Tf32PhaseRuns.
From Kcert.Analyses.numerics Require Import Tf32PhaseConvNumerics.
From Kcert.Analyses.plans Require Import Tf32PhaseConvPlan.
From Kcert.Numerics.output Require Import Tf32PhaseConvNativeRefinement.
From Kcert.Spec.machine Require Import WgmmaTf32Contraction WgmmaSplitTf32Contraction WgmmaExpandedTf32Contraction WgmmaWideContraction PresplitTf32Gemm WgmmaPresplitContraction.
From Kcert.Spec.target Require Import WgmmaTf32Numerics.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry GemmSourceTemplate GemmSourceFacts GemmSourceKernel GemmSourceValues GemmPresplitTemplate GemmPresplitKernel GemmPresplitRecipe.
From Kcert.Analyses.wgmma Require Import WgmmaLayout WgmmaTf32Output WgmmaGemmPlan WgmmaSplitOutput WgmmaWidePlan WgmmaPresplitWords WgmmaPresplitPlan.
From Kcert.Analyses.numerics Require Import WgmmaSplitNumerics WgmmaGemmNumerics WgmmaPresplitNumerics.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan.
From Kcert.Emit Require Import WgmmaTf32GemmPrinter WgmmaWideGemmPrinter WgmmaPresplitGemmPrinter.
From Kcert.Core Require Import OrderedTileGemmRefinement.
From Kcert.Numerics.output Require Import WgmmaPresplitNativeRefinement.
From Kcert.Spec.machine Require Import PresplitStage.
From Kcert.Analyses.wgmma Require Import WgmmaPresplitInkernel.
From Kcert.Numerics.output Require Import WgmmaPresplitInkernelRefinement.
From Kcert.Numerics.output Require Import WgmmaWideNativeRefinement WgmmaWideViewsRefinement.
From Kcert.Analyses.numerics Require Import WgmmaWideNumerics.
From Kcert.Analyses.wgmma Require Import WgmmaWideRuns.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Analyses.split_tf32 Require Import SplitTf32Output.
From Kcert.Spec.profiles.h100_v0 Require Import MmaTf32Numerics.
From Kcert.Analyses.split_tf32 Require Import H100Tf32Profile.
From Kcert.Spec.machine Require Import WgmmaConvContraction.
From Kcert.Analyses.wgmma Require Import WgmmaConvPlan.
From Kcert.Analyses.numerics Require Import WgmmaConvNumerics.
From Kcert.Emit Require Import WgmmaConvPrinter.
From Kcert.Spec.machine Require Import Tf32ConvFlagged.
From Kcert.Analyses.tf32conv Require Import Tf32ConvFlaggedRuns.
From Kcert.Analyses.tf32conv Require Import Tf32ConvEpilogueTemplate.
From Kcert.Analyses.plans Require Import Tf32RowConvPlan.
From Kcert.Numerics.output Require Import Tf32RowConvEpilogueRefinement.
From Kcert.Analyses.tf32conv Require Import Tf32ConvInterleaveTemplate Tf32ConvInterleaveIndex Tf32ConvInterleaveKernel.
From Kcert.Analyses.plans Require Import Tf32RowConvPlan.
From Kcert.Numerics.output Require Import Tf32RowConvInterleaveRefinement.
From Kcert.Emit Require Import WgmmaConvEpiloguePrinter.
From Kcert.Numerics.output Require Import WgmmaConvEpilogueRefinement.
From Kcert.Analyses.ordered_gemm Require Import GemmPresplitEpilogueTemplate GemmPresplitEpilogueKernel.
From Kcert.Emit Require Import WgmmaPresplitEpiloguePrinter.
From Kcert.Numerics.output Require Import WgmmaPresplitEpilogueRefinement.
From Kcert.Spec.machine Require Import WgmmaConvUnguarded.
From Kcert.Analyses.numerics Require Import WgmmaConvPremised.
From Kcert.Spec.machine Require Import WgmmaConvVolume.
From Kcert.Analyses.numerics Require Import WgmmaConvVolumeNumerics.

(** The A100 instances below are checked by conversion against the profile theorems; the
    budget recursion is compared by its arguments, never unfolded (#561). *)
Local Strategy opaque [Kcert.Spec.ir.AccumulationBudget.accumulation_error_budget].

Theorem source_api_tf32_mma_refinement_views_at : forall params,tc_profile_admissible params -> forall target (session:source_session target) bits sites source function plan values entries
  native,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  let original:=source_api_native_origin target session in
  tc_native_plan_of (Some original) bits (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session))
    sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  forall recipe,tc_check_recipe function=Some recipe ->
  let s:=tcp_shape plan in let grid:=tcp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview allocation final,
  nth_error values (tcr_rows_position recipe)=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  argument_view values (tcr_input_position recipe)=Some xview /\
  argument_view values (tcr_weight_position recipe)=Some wview /\
  argument_view values (tcr_output_position recipe)=Some output_view /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (tc_source_payload s cfg context memory xview wview) (seq 0 (rows*tc_out_length s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  (exists actions state,tc_run native s rows grid w x actions tc_initial state /\ tc_finished s rows grid state) /\
  (forall actions state,tc_run native s rows grid w x actions tc_initial state ->
    (forall action next,~tc_step native s rows grid w x action state next) ->
    tc_finished s rows grid state /\ tc_outputs_related_at params s cfg context memory xview wview rows state).
Proof.
  intros params Admissible target session bits sites source function plan values entries native Conforming Responds original Selected BoundPlan Input
    recipe Given s grid cfg context memory.
  destruct (tc_native_plan_requires_recipe _ _ _ _ _ _ Selected)
    as [actual [found [Origin [Bits [Found [Matches [Flag [ShapeIs [block [gridz [input_extent [weight_extent [output_extent
      [Dimensions [Block [GridPositive [GridIs [InputExtent [WeightExtent [OutputExtent Site]]]]]]]]]]]]]]]]]]]].
  injection Origin as <-.
  rewrite Given in Found;injection Found as Same;subst found;rename Given into Recipe.
  fold s in ShapeIs;clearbody s;subst s.
  destruct (tc_check_recipe_sound _ _ Recipe) as [Decoded SourceRecipe].
  destruct (tc_source_recipe_sound _ _ _ _ _ _ _ _ SourceRecipe)
    as [Described [Ids [SourceShape [SourceChecked [InputPosition [WeightPosition [OutputPosition [RowsPosition [Views RowsAt]]]]]]]]].
  set (syntax:=tcr_syntax recipe) in *;set (ids:=tcr_ids recipe) in *;set (s:=tcr_shape recipe) in *;assert (SIs:tcr_shape recipe=s) by reflexivity;clearbody s.
  pose proof (tc_source_checkb_sound _ _ _ SourceChecked) as Facts.
  pose proof (tc_shape_validb_facts _ (tsf_shape _ _ _ Facts)) as Shape.
  unfold tc_views_checkb in Views;repeat rewrite Bool.andb_true_iff in Views.
  destruct Views as [[[InputView WeightView] OutputView] ReadViews].
  unfold tc_origin_matchesb in Matches.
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
  set (parameters:=decoded_function_parameters (tcr_decoded recipe)) in *.
  (* The caller bound on [rows]. *)
  apply existsb_exists in Site as [[[position identity] upper] [Member SiteChecked]].
  unfold tc_bound_siteb in SiteChecked;repeat rewrite Bool.andb_true_iff in SiteChecked.
  destruct SiteChecked as [[[[[[[SitePosition SiteIdentity] SitePositive] Covered] SizeBound] InputCovered] WeightCovered]
    BatchCovered].
  apply Nat.eqb_eq in SitePosition,SiteIdentity;subst position identity.
  unfold tc_sizes_boundb in SizeBound.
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
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment OutputView) as [output_view [ViewBound _]].
  destruct (wf_position_from_sound _ _ _ _ OutputPosition) as [_ [out_type ViewAt]];rewrite Nat.sub_0_r in ViewAt.
  destruct (ParameterEnvironment _ _ _ ViewAt) as [view_binding [ViewValue ViewKnown]].
  rewrite ViewBound in ViewKnown;injection ViewKnown as <-.
  assert (Output:argument_view values (tcr_output_position recipe)=Some output_view)
    by (unfold argument_view;rewrite ViewValue;reflexivity).
  (* Index sizes of the source. *)
  pose proof (tcs_oc_max _ Shape) as OcMax;pose proof (tcs_terms _ Shape) as TermsMax;pose proof (tcs_ic8 _ Shape) as Ic8.
  pose proof (tcs_blocks _ Shape) as Blocks;pose proof (tcs_kernel _ Shape) as Kernel;pose proof (tcs_length _ Shape) as Length.
  assert (Sizes:tc_source_sizes s rows).
  { unfold tc_source_sizes.
    assert (RowsIn:(rows*Z.of_nat (tc_in_channels s*tc_length s)<=(upper-1)*Z.of_nat (tc_in_channels s*tc_length s))%Z)
      by (apply Z.mul_le_mono_nonneg_r;lia).
    assert (RowsOut:(rows*Z.of_nat (tc_out_length s)<=(upper-1)*Z.of_nat (tc_out_length s))%Z)
      by (apply Z.mul_le_mono_nonneg_r;lia).
    set (A:=Z.of_nat (tc_in_channels s*tc_length s)) in *;set (B:=Z.of_nat (tc_out_length s)) in *.
    set (C:=(Z.of_nat (tc_out_channels s)*Z.of_nat (tc_terms s))%Z) in *.
    set (D:=(Z.of_nat (tc_terms s)*Z.of_nat (tc_length s))%Z) in *.
    set (E:=(rows*A)%Z) in *;set (F:=((upper-1)*A)%Z) in *;set (G:=(rows*B)%Z) in *;set (H:=((upper-1)*B)%Z) in *.
    lia. }
  destruct (tc_source_kernel_bytes syntax ids s parameters (tcr_output_position recipe) cfg context Facts OutputView ReadViews
    (ex_intro _ out_type ViewAt) (argument_environment arguments) (session_schema _ session) values entries output_view xview wview
    rows budget [] final Contract Flag ParameterEnvironment Output ContextChecked Hx Hw RowsKnown ltac:(lia) Sizes Run)
    as [_ [allocation [Present Bytes]]].
  set (n:=Z.to_nat rows).
  assert (Seq:Z.to_nat (rows*Z.of_nat (tc_out_length s))=(n*tc_out_length s)%nat) by (unfold n;lia).
  rewrite Seq in Bytes.
  assert (InputArgument:argument_view values (tcr_input_position recipe)=Some xview).
  { destruct (wf_position_from_sound _ _ _ _ InputPosition) as [_ [in_type InputAt]];rewrite Nat.sub_0_r in InputAt.
    destruct (ParameterEnvironment _ _ _ InputAt) as [input_binding [InputValue InputKnown]].
    rewrite Hx in InputKnown;injection InputKnown as <-;unfold argument_view;rewrite InputValue;reflexivity. }
  assert (WeightArgument:argument_view values (tcr_weight_position recipe)=Some wview).
  { destruct (wf_position_from_sound _ _ _ _ WeightPosition) as [_ [weight_type WeightAt]];rewrite Nat.sub_0_r in WeightAt.
    destruct (ParameterEnvironment _ _ _ WeightAt) as [weight_binding [WeightValue WeightKnown]].
    rewrite Hw in WeightKnown;injection WeightKnown as <-;unfold argument_view;rewrite WeightValue;reflexivity. }
  pose proof RowsValue as RowsArgument.
  replace rows with (Z.of_nat n) in RowsArgument by (unfold n;lia).
  exists n,output_view,xview,wview,allocation,final.
  split;[exact RowsArgument|split;[exact InputArgument|split;[exact WeightArgument|split;[exact Output|]]]].
  split;[exact Execute|split;[exact Present|split;[exact Bytes|]]].
  (* The machine. *)
  assert (Valid:forall view,tc_words_valid (tc_view_words cfg context memory view))
    by (intros view i;apply tc_load_word_valid).
  assert (ShapeValid:tc_shape_validb s=true) by exact (tsf_shape _ _ _ Facts).
  assert (GridPos:(0<grid)%nat) by (unfold grid;rewrite GridIs;lia).
  cbv zeta.
  split.
  - exact (tc_finished_run_exists native s n grid _ _ ShapeValid GridPos params Admissible Conforming Responds (Valid wview) (Valid xview) tc_initial
      (tc_initial_inv native s n grid _ _ GridPos)).
  - intros actions state Runs Maximal.
    pose proof (tc_run_inv_preserved native s n grid _ _ ShapeValid GridPos actions tc_initial state
      (tc_initial_inv native s n grid _ _ GridPos) Runs) as Inv.
    pose proof (tc_maximal_finished native s n grid _ _ ShapeValid GridPos params Admissible Conforming Responds (Valid wview) (Valid xview) state Inv
      Maximal) as Done.
    split;[exact Done|].
    intros idx Idx r.
    assert (LoutPos:(0<tc_out_length s)%nat) by (unfold tc_out_length;lia).
    assert (OcPos:(0<tc_out_channels s)%nat) by (pose proof (tcs_warps _ Shape);pose proof (tcs_oc16 _ Shape);lia).
    rewrite (tc_source_word_value s cfg context memory xview wview idx OcPos LoutPos).
    exact (tc_finished_outputs_related_at params Admissible native s n grid _ _ state Conforming ShapeValid GridPos (Valid wview) (Valid xview) Inv Done idx Idx).
Qed.
Theorem source_api_tf32_mma_refinement_views : forall target (session:source_session target) bits sites source function plan values entries
  native,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  let original:=source_api_native_origin target session in
  tc_native_plan_of (Some original) bits (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session))
    sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  forall recipe,tc_check_recipe function=Some recipe ->
  let s:=tcp_shape plan in let grid:=tcp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview allocation final,
  nth_error values (tcr_rows_position recipe)=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  argument_view values (tcr_input_position recipe)=Some xview /\
  argument_view values (tcr_weight_position recipe)=Some wview /\
  argument_view values (tcr_output_position recipe)=Some output_view /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (tc_source_payload s cfg context memory xview wview) (seq 0 (rows*tc_out_length s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  (exists actions state,tc_run native s rows grid w x actions tc_initial state /\ tc_finished s rows grid state) /\
  (forall actions state,tc_run native s rows grid w x actions tc_initial state ->
    (forall action next,~tc_step native s rows grid w x action state next) ->
    tc_finished s rows grid state /\ tc_outputs_related s cfg context memory xview wview rows state).
Proof. exact (source_api_tf32_mma_refinement_views_at _ a100_tc_profile_admissible). Qed.

(** ** Machine facts. A finished state has no further step. *)
Lemma tc_finished_maximal : forall native s rows grid w x state,
  (0<grid)%nat -> tc_finished s rows grid state ->
  forall action next,~tc_step native s rows grid w x action state next.
Proof.
  intros native s rows grid w x state Grid Finished action next Step.
  inversion Step as [bid wp ? value Bid Wp Tile Values];subst.
  pose proof (Finished bid wp Bid Wp) as Count.
  set (c:=tc_progress state bid wp) in *.
  unfold tc_block_tile in Tile.
  assert (Less:(c<tc_block_count s rows grid bid)%nat).
  { unfold tc_block_count;destruct (Nat.ltb_spec bid (tc_tiles s rows));[|lia].
    apply (Nat.lt_le_trans _ ((c*grid+grid)/grid));[rewrite (Nat.div_add_l c grid grid) by lia;rewrite Nat.div_same by lia;lia|].
    apply Nat.Div0.div_le_mono;lia. }
  lia.
Qed.

(** ** The stage semantics. *)
Definition tc_published_word (state:tc_state) idx := match tc_log_word (tc_log state) idx with Some v=>v | None=>0%Z end.
(** The caller memory with the first [count] words of the output view replaced by [payload]. *)
Definition tc_stage_memory (memory:byte_memory) output_view allocation count (payload:nat->list Z) :=
  subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells payload (seq 0 count) (allocation_cells allocation)).
(** The caller arguments at the recipe's positions. *)
(** The data condition of a TF32 mma.sync stage (#1026): every word of its input and weight views is zero or not
    subnormal (the split-TF32 stages: zero or at least 2^-103), so that its operands are inside the device premise.
    It is a caller-side condition on the memory the stage reads, not checked by the pipeline checker. *)
Definition mma_words_normal_at target (positions:list nat) values entries : Prop :=
  forall position view,In position positions -> argument_view values position=Some view ->
  tc_words_normal (tc_view_words (source_contract_memory target) (source_subgroup_context target) (listed_memory entries) view).
Definition mma_words_split_at target (positions:list nat) values entries : Prop :=
  forall position view,In position positions -> argument_view values position=Some view ->
  sw_words_split_normal (tc_view_words (source_contract_memory target) (source_subgroup_context target) (listed_memory entries) view).
(** The split-TF32 GEMM stage's condition: every guarded word of its A and B views splits into zero-or-normal
    words ([SplitTf32Output.sg_words_split_ok]; a split-normal word has it, [sg_split_ok_of_normal]). *)
Definition mma_words_split_ok_at target (positions:list nat) values entries : Prop :=
  forall position view,In position positions -> argument_view values position=Some view ->
  sg_words_split_ok (tc_view_words (source_contract_memory target) (source_subgroup_context target) (listed_memory entries) view).
Lemma mma_words_split_ok_two : forall target p q values entries view view',
  mma_words_split_ok_at target [p;q] values entries -> argument_view values p=Some view -> argument_view values q=Some view' ->
  sg_words_split_ok (tc_view_words (source_contract_memory target) (source_subgroup_context target) (listed_memory entries) view) /\
  sg_words_split_ok (tc_view_words (source_contract_memory target) (source_subgroup_context target) (listed_memory entries) view').
Proof. intros target p q values entries view view' C P Q;split;[apply (C p)|apply (C q)];cbn;auto. Qed.
Lemma mma_words_normal_two : forall target p q values entries view view',
  mma_words_normal_at target [p;q] values entries -> argument_view values p=Some view -> argument_view values q=Some view' ->
  tc_words_normal (tc_view_words (source_contract_memory target) (source_subgroup_context target) (listed_memory entries) view) /\
  tc_words_normal (tc_view_words (source_contract_memory target) (source_subgroup_context target) (listed_memory entries) view').
Proof. intros target p q values entries view view' C P Q;split;[apply (C p)|apply (C q)];cbn;auto. Qed.
Lemma mma_words_split_two : forall target p q values entries view view',
  mma_words_split_at target [p;q] values entries -> argument_view values p=Some view -> argument_view values q=Some view' ->
  sw_words_split_normal (tc_view_words (source_contract_memory target) (source_subgroup_context target) (listed_memory entries) view) /\
  sw_words_split_normal (tc_view_words (source_contract_memory target) (source_subgroup_context target) (listed_memory entries) view').
Proof. intros target p q values entries view view' C P Q;split;[apply (C p)|apply (C q)];cbn;auto. Qed.

Definition tc_stage_views (recipe:tc_recipe) values rows output_view xview wview :=
  nth_error values (tcr_rows_position recipe)=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  argument_view values (tcr_input_position recipe)=Some xview /\
  argument_view values (tcr_weight_position recipe)=Some wview /\
  argument_view values (tcr_output_position recipe)=Some output_view.

Definition tc_stage_result native target (plan:tc_print_plan) recipe values entries result : Prop :=
  let s:=tcp_shape plan in let grid:=tcp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview allocation actions state,
  tc_stage_views recipe values rows output_view xview wview /\
  memory (view_allocation output_view)=Some allocation /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  tc_run native s rows grid w x actions tc_initial state /\
  (forall action next,~tc_step native s rows grid w x action state next) /\
  byte_memory_equiv result (tc_stage_memory memory output_view allocation (rows*tc_out_length s)
    (fun idx=>encode_integer (config_byte_order cfg) Store32 (tc_published_word state idx))).

Definition tc_stage_relation target (plan:tc_print_plan) recipe values entries source result : Prop :=
  let s:=tcp_shape plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview allocation (published:nat->Z),
  tc_stage_views recipe values rows output_view xview wview /\
  memory (view_allocation output_view)=Some allocation /\
  byte_memory_equiv source (tc_stage_memory memory output_view allocation (rows*tc_out_length s)
    (tc_source_payload s cfg context memory xview wview)) /\
  byte_memory_equiv result (tc_stage_memory memory output_view allocation (rows*tc_out_length s)
    (fun idx=>encode_integer (config_byte_order cfg) Store32 (published idx))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  forall idx,(idx<rows*tc_out_length s)%nat ->
    let r:=(idx/tc_out_length s)%nat in
    tc_output_related (tc_output_budget s w x (r/tc_out_channels s) (r mod tc_out_channels s) (idx mod tc_out_length s))
      (tc_source_word s cfg context memory xview wview idx) (published idx).

Definition tc_mixed_stage native target (component:source_pipeline_component target) plan recipe : mixed_pipeline_stage target :=
  {|mixed_stage_component:=component;mixed_stage_result:=tc_stage_result native target plan recipe;
    mixed_stage_relation:=tc_stage_relation target plan recipe;
    mixed_stage_condition:=fun _ _=>True|}.

Definition tc_stage_relation_at params target (plan:tc_print_plan) recipe values entries source result : Prop :=
  let s:=tcp_shape plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview allocation (published:nat->Z),
  tc_stage_views recipe values rows output_view xview wview /\
  memory (view_allocation output_view)=Some allocation /\
  byte_memory_equiv source (tc_stage_memory memory output_view allocation (rows*tc_out_length s)
    (tc_source_payload s cfg context memory xview wview)) /\
  byte_memory_equiv result (tc_stage_memory memory output_view allocation (rows*tc_out_length s)
    (fun idx=>encode_integer (config_byte_order cfg) Store32 (published idx))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  forall idx,(idx<rows*tc_out_length s)%nat ->
    let r:=(idx/tc_out_length s)%nat in
    tc_output_related (tc_output_budget_at params s w x (r/tc_out_channels s) (r mod tc_out_channels s) (idx mod tc_out_length s))
      (tc_source_word s cfg context memory xview wview idx) (published idx).
Definition tc_mixed_stage_at params native target (component:source_pipeline_component target) plan recipe : mixed_pipeline_stage target :=
  {|mixed_stage_component:=component;mixed_stage_result:=tc_stage_result native target plan recipe;
    mixed_stage_relation:=tc_stage_relation_at params target plan recipe;
    mixed_stage_condition:=fun _ _=>True|}.
(** ** Supporting facts. *)
Lemma tc_stage_views_unique : forall recipe values rows output_view xview wview rows' output_view' xview' wview',
  tc_stage_views recipe values rows output_view xview wview ->
  tc_stage_views recipe values rows' output_view' xview' wview' ->
  rows'=rows /\ output_view'=output_view /\ xview'=xview /\ wview'=wview.
Proof.
  intros recipe values rows output_view xview wview rows' output_view' xview' wview' [R [X [W O]]] [R' [X' [W' O']]].
  rewrite R in R';rewrite X in X';rewrite W in W';rewrite O in O'.
  injection R' as R';injection X' as X';injection W' as W';injection O' as O'.
  repeat split;[lia|congruence|congruence|congruence].
Qed.

Lemma write_bytes_initialized_extension : forall cells offset bytes,Forall byte_valid bytes ->
  cells_initialized_extension cells (write_bytes cells offset bytes).
Proof.
  intros cells offset bytes Valid address [byte [Cell ByteValid]];unfold cell_initialized,write_bytes.
  destruct ((offset<=?address)%Z && (address<?offset+Z.of_nat (List.length bytes))%Z) eqn:Range;[|exists byte;split;assumption].
  apply Bool.andb_true_iff in Range as [Low High];apply Z.leb_le in Low;apply Z.ltb_lt in High.
  destruct (nth_error bytes (Z.to_nat (address-offset))) as [written|] eqn:Written.
  - exists written;split;[reflexivity|].
    apply (proj1 (Forall_forall _ _) Valid);eapply nth_error_In;exact Written.
  - apply nth_error_None in Written;lia.
Qed.
Lemma reference_cells_initialized_extension : forall payload outputs cells,
  (forall output,Forall byte_valid (payload output)) ->
  cells_initialized_extension cells (warp_fold_reference_cells payload outputs cells).
Proof.
  intros payload outputs cells Valid;induction outputs as [|output older IH];cbn [warp_fold_reference_cells].
  - intros address Initialized;exact Initialized.
  - intros address Initialized;apply write_bytes_initialized_extension;[apply Valid|apply IH;exact Initialized].
Qed.
Lemma tc_stage_memory_extension : forall memory output_view allocation count payload,
  memory (view_allocation output_view)=Some allocation -> (forall output,Forall byte_valid (payload output)) ->
  memory_initialized_extension memory (tc_stage_memory memory output_view allocation count payload).
Proof.
  intros memory output_view allocation count payload Present Valid id.
  unfold tc_stage_memory,subgroup_output_memory,replace_allocation.
  destruct (Nat.eqb id (view_allocation output_view)) eqn:Same.
  - apply Nat.eqb_eq in Same;subst id;rewrite Present;split;[reflexivity|].
    apply reference_cells_initialized_extension;exact Valid.
  - destruct (memory id);[split;[reflexivity|intros address Initialized;exact Initialized]|exact I].
Qed.
Lemma tc_stage_memory_caller_result : forall values entries output_view allocation count payload,
  listed_memory entries (view_allocation output_view)=Some allocation ->
  byte_memory_equiv (caller_result (serial_input values entries)
    (tc_stage_memory (listed_memory entries) output_view allocation count payload))
    (tc_stage_memory (listed_memory entries) output_view allocation count payload).
Proof.
  intros values entries output_view allocation count payload Present id.
  unfold caller_result;cbn [serial_input input_caller].
  destruct (existsb (fun entry=>Nat.eqb id (entry_identity entry)) entries) eqn:Listed.
  - destruct (tc_stage_memory _ _ _ _ _ id);[apply allocation_equiv_refl|exact I].
  - unfold tc_stage_memory,subgroup_output_memory,replace_allocation.
    assert (Absent:forall other,listed_memory entries id=Some other -> False).
    { intros other Lookup.
      destruct (lookup_allocation_entry _ _ _ Lookup) as [entry [Member [Identity _]]].
      assert (existsb (fun entry=>Nat.eqb id (entry_identity entry)) entries=true)
        by (apply existsb_exists;exists entry;split;[exact Member|apply Nat.eqb_eq;symmetry;exact Identity]).
      congruence. }
    destruct (Nat.eqb id (view_allocation output_view)) eqn:Same.
    + apply Nat.eqb_eq in Same;subst id;exfalso;exact (Absent _ Present).
    + destruct (listed_memory entries id) as [other|] eqn:Lookup;[exfalso;exact (Absent _ eq_refl)|exact I].
Qed.

Lemma pipeline_component_input_check : forall target component values entries,
  pipeline_component_callers target component values entries ->
  source_api_input_check target (pipeline_session _ component)
    (initial_source_stage _ _ _ _ (session_admission _ (pipeline_session _ component))) values entries=true.
Proof.
  intros target component values entries Caller.
  destruct Caller as [actual [caller [Equal [Contract Globals]]]];injection Equal as Values Entries;subst actual caller.
  unfold source_api_input_check;apply Bool.andb_true_iff;split;[apply check_input_contract_spec;exact Contract|exact Globals].
Qed.
Lemma pipeline_component_source_execution : forall target component values entries final,
  pipeline_component_callers target component values entries ->
  source_api_execute target (pipeline_session _ component)
    (initial_source_stage _ _ _ _ (session_admission _ (pipeline_session _ component))) values entries=Returned ([],final) ->
  exists source,pipeline_component_outcome target false component values entries source /\
    byte_memory_equiv (caller_result (serial_input values entries) final) source.
Proof.
  intros target component values entries final Caller Execute.
  destruct (source_stage_outcome_exists _ _ _ _ _ _ Caller) as [source Outcome].
  exists source;split;[exact Outcome|].
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct Caller as [actual [caller [Equal [Contract Globals]]]];injection Equal as Values Entries;subst actual caller.
  unfold source_api_execute in Execute;rewrite Input in Execute.
  unfold source_api_run in Execute;cbn [initial_source_stage stage_checked] in Execute.
  destruct (attach_arguments _ values) as [arguments| | | |] eqn:Attached;try discriminate.
  exact (serial_stage_outcome_matches_evaluation _ _ _ _ _ _ _ _ _ _ _ Contract Globals Attached Execute Outcome).
Qed.

Lemma tc_pipeline_plan_premises : forall target component plan recipe,
  tc_pipeline_plan target component=Some (plan,recipe) ->
  let session:=pipeline_session _ component in let original:=source_api_native_origin target session in
  exists sites function,
  tc_native_plan_of (Some original) (tc_pipeline_bits target)
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan /\
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session)
    (stage_source _ _ _ _ _ (pipeline_handle _ component))=Some sites /\
  tc_check_recipe function=Some recipe.
Proof.
  intros target component plan recipe Planned session original;unfold tc_pipeline_plan in Planned.
  destruct (contract_native_bound_plan _ _ _ _) as [sites|] eqn:Sites;[|discriminate].
  destruct (normalized_single_function _) as [function|];[|discriminate].
  destruct (tc_native_plan_of _ _ _ _ _) as [found|] eqn:Selected;[|discriminate].
  destruct (tc_check_recipe function) as [checked|] eqn:Recipe;[|discriminate].
  injection Planned as <- <-.
  exists sites,function;split;[first [exact Selected|reflexivity]|split;[first [exact Sites|reflexivity]|first [exact Recipe|reflexivity]]].
Qed.

(** ** The TF32 stage satisfies the mixed stage obligations under the device premises. *)
Theorem tc_mixed_stage_sound_at : forall params,tc_profile_admissible params -> forall native target component plan recipe,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  tc_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_sound target (tc_mixed_stage_at params native target component plan recipe).
Proof.
  intros params Admissible native target component plan recipe Conforming Responds Planned values entries result Caller Cond Result.
  destruct (tc_pipeline_plan_premises _ _ _ _ Planned) as [sites [function [Selected [Sites Recipe]]]].
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct (source_api_tf32_mma_refinement_views_at params Admissible target (pipeline_session _ component) _ sites _ function plan values entries native
    Conforming Responds Selected Sites Input recipe Recipe)
    as [rows [output_view [xview [wview [allocation [final [RowsAt [XAt [WAt [OAt [Execute [Present [Final RefMachine]]]]]]]]]]]]].
  cbv zeta in RefMachine;destruct RefMachine as [_ Maximal].
  cbn [tc_mixed_stage_at mixed_stage_result] in Result.
  destruct Result as [rows' [output_view' [xview' [wview' [allocation' [actions [state [Views [Present' [Run [Maximal' Equal]]]]]]]]]]].
  destruct (tc_stage_views_unique _ _ _ _ _ _ _ _ _ _ (conj RowsAt (conj XAt (conj WAt OAt))) Views) as [-> [-> [-> ->]]].
  rewrite Present in Present';injection Present' as <-.
  destruct (pipeline_component_source_execution _ _ _ _ _ Caller Execute) as [source [Outcome Source]].
  exists source;split;[exact Outcome|split].
  - exists rows,output_view,xview,wview,allocation,(tc_published_word state).
    split;[exact (conj RowsAt (conj XAt (conj WAt OAt)))|split;[exact Present|split;[|split;[exact Equal|]]]].
    + eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact Source|].
      eapply byte_memory_equiv_trans;[apply caller_result_equiv;exact Final|].
      apply tc_stage_memory_caller_result;exact Present.
    + intros w x idx Idx r.
      destruct (Maximal actions state Run Maximal') as [_ Related].
      destruct (Related idx Idx) as [v [Log Within]].
      unfold tc_published_word;rewrite Log;exact Within.
  - eapply memory_initialized_extension_trans;[apply tc_stage_memory_extension;[exact Present|intros;apply encode_integer_valid]|].
    apply initialized_extension_equiv,byte_memory_equiv_sym;exact Equal.
Qed.
Theorem tc_mixed_stage_sound : forall native target component plan recipe,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  tc_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_sound target (tc_mixed_stage native target component plan recipe).
Proof. exact (tc_mixed_stage_sound_at _ a100_tc_profile_admissible). Qed.
Theorem tc_mixed_stage_progress_at : forall params,tc_profile_admissible params -> forall native target component plan recipe,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  tc_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_progress target (tc_mixed_stage_at params native target component plan recipe).
Proof.
  intros params Admissible native target component plan recipe Conforming Responds Planned values entries Caller Cond.
  destruct (tc_pipeline_plan_premises _ _ _ _ Planned) as [sites [function [Selected [Sites Recipe]]]].
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct (source_api_tf32_mma_refinement_views_at params Admissible target (pipeline_session _ component) _ sites _ function plan values entries native
    Conforming Responds Selected Sites Input recipe Recipe)
    as [rows [output_view [xview [wview [allocation [final [RowsAt [XAt [WAt [OAt [_ [Present [_ RefMachine]]]]]]]]]]]]].
  cbv zeta in RefMachine;destruct RefMachine as [Exists _].
  destruct Exists as [actions [state [Run Finished]]].
  destruct (tc_native_plan_requires_recipe _ _ _ _ _ _ Selected)
    as [_ [_ [_ [_ [_ [_ [_ [_ [_ [gridz [_ [_ [_ [_ [_ [GridPositive [GridIs _]]]]]]]]]]]]]]]]].
  eexists;exists rows,output_view,xview,wview,allocation,actions,state.
  split;[exact (conj RowsAt (conj XAt (conj WAt OAt)))|split;[exact Present|split;[exact Run|split]]].
  - apply tc_finished_maximal;[rewrite GridIs;lia|exact Finished].
  - apply byte_memory_equiv_refl.
Qed.
Theorem tc_mixed_stage_progress : forall native target component plan recipe,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  tc_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_progress target (tc_mixed_stage native target component plan recipe).
Proof. exact (tc_mixed_stage_progress_at _ a100_tc_profile_admissible). Qed.

(** ** The split-TF32 GEMM stage (#433). *)
Lemma sg_finished_maximal : forall native s t A B rows kact grid state,
  (0<grid)%nat -> sg_finished s t rows grid state ->
  forall action next,~sg_step native s t A B rows kact grid action state next.
Proof.
  intros native s t A B rows kact grid state Grid Finished action next Step.
  inversion Step as [bid0 state0 value Bid Tile Values];subst;rename action into bid.
  pose proof (Finished bid Bid) as Count.
  set (c:=sg_progress state bid) in *.
  unfold tc_block_tile in Tile.
  assert (Less:(c<sg_block_count s t rows grid bid)%nat).
  { unfold sg_block_count;destruct (Nat.ltb_spec bid (sg_tiles s t rows));[|lia].
    apply (Nat.lt_le_trans _ ((c*grid+grid)/grid));[rewrite (Nat.div_add_l c grid grid) by lia;rewrite Nat.div_same by lia;lia|].
    apply Nat.Div0.div_le_mono;lia. }
  lia.
Qed.

Definition sg_published_word (state:sg_state) idx := match sg_log_word (sg_log state) idx with Some v=>v | None=>0%Z end.
(** The caller arguments at the recipe's positions. *)
Definition sg_stage_views (recipe:gm_recipe) values rows kact output_view aview bview :=
  nth_error values (gpos_rows (gmr_positions recipe))=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  nth_error values (gpos_count (gmr_positions recipe))=Some (ScalarBinding (Bits Index (Z.of_nat kact))) /\
  argument_view values (gpos_a (gmr_positions recipe))=Some aview /\
  argument_view values (gpos_b (gmr_positions recipe))=Some bview /\
  argument_view values (gpos_c (gmr_positions recipe))=Some output_view.
(** The source words of the stage: the declared chain of the split body. *)
Definition sg_source_payload s cfg (A B:nat->Z) kact :=
  fun idx=>encode_integer (config_byte_order cfg) Store32 (gt_chain s A B kact (idx/gt_columns s) (idx mod gt_columns s)).

Definition sg_stage_result native target (plan:sg_print_plan) recipe values entries result : Prop :=
  let s:=sgp_shape plan in let t:=sgp_tile plan in let grid:=sgp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows kact output_view aview bview allocation actions state,
  sg_stage_views recipe values rows kact output_view aview bview /\
  memory (view_allocation output_view)=Some allocation /\
  let A:=tc_view_words cfg context memory aview in let B:=tc_view_words cfg context memory bview in
  sg_run native s t A B rows kact grid actions sg_initial state /\
  (forall action next,~sg_step native s t A B rows kact grid action state next) /\
  byte_memory_equiv result (tc_stage_memory memory output_view allocation (rows*gt_columns s)
    (fun idx=>encode_integer (config_byte_order cfg) Store32 (sg_published_word state idx))).

Definition sg_stage_relation target (plan:sg_print_plan) recipe values entries source result : Prop :=
  let s:=sgp_shape plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows kact output_view aview bview allocation (published:nat->Z),
  sg_stage_views recipe values rows kact output_view aview bview /\
  memory (view_allocation output_view)=Some allocation /\
  let A:=tc_view_words cfg context memory aview in let B:=tc_view_words cfg context memory bview in
  byte_memory_equiv source (tc_stage_memory memory output_view allocation (rows*gt_columns s) (sg_source_payload s cfg A B kact)) /\
  byte_memory_equiv result (tc_stage_memory memory output_view allocation (rows*gt_columns s)
    (fun idx=>encode_integer (config_byte_order cfg) Store32 (published idx))) /\
  forall idx,(idx<rows*gt_columns s)%nat ->
    let r:=(idx/gt_columns s)%nat in let c:=(idx mod gt_columns s)%nat in
    tc_output_related (sg_output_budget s A B kact r c) (gt_chain s A B kact r c) (published idx).

Definition sg_mixed_stage native target (component:source_pipeline_component target) plan recipe : mixed_pipeline_stage target :=
  {|mixed_stage_component:=component;mixed_stage_result:=sg_stage_result native target plan recipe;
    mixed_stage_relation:=sg_stage_relation target plan recipe;
    mixed_stage_condition:=mma_words_split_ok_at target [gpos_a (gmr_positions recipe);gpos_b (gmr_positions recipe)]|}.

Definition sg_stage_relation_at params target (plan:sg_print_plan) recipe values entries source result : Prop :=
  let s:=sgp_shape plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows kact output_view aview bview allocation (published:nat->Z),
  sg_stage_views recipe values rows kact output_view aview bview /\
  memory (view_allocation output_view)=Some allocation /\
  let A:=tc_view_words cfg context memory aview in let B:=tc_view_words cfg context memory bview in
  byte_memory_equiv source (tc_stage_memory memory output_view allocation (rows*gt_columns s) (sg_source_payload s cfg A B kact)) /\
  byte_memory_equiv result (tc_stage_memory memory output_view allocation (rows*gt_columns s)
    (fun idx=>encode_integer (config_byte_order cfg) Store32 (published idx))) /\
  forall idx,(idx<rows*gt_columns s)%nat ->
    let r:=(idx/gt_columns s)%nat in let c:=(idx mod gt_columns s)%nat in
    tc_output_related (sg_output_budget_at params s A B kact r c) (gt_chain s A B kact r c) (published idx).
Definition sg_mixed_stage_at params native target (component:source_pipeline_component target) plan recipe : mixed_pipeline_stage target :=
  {|mixed_stage_component:=component;mixed_stage_result:=sg_stage_result native target plan recipe;
    mixed_stage_relation:=sg_stage_relation_at params target plan recipe;
    mixed_stage_condition:=mma_words_split_ok_at target [gpos_a (gmr_positions recipe);gpos_b (gmr_positions recipe)]|}.
Lemma sg_stage_views_unique : forall recipe values rows kact output_view aview bview rows' kact' output_view' aview' bview',
  sg_stage_views recipe values rows kact output_view aview bview ->
  sg_stage_views recipe values rows' kact' output_view' aview' bview' ->
  rows'=rows /\ kact'=kact /\ output_view'=output_view /\ aview'=aview /\ bview'=bview.
Proof.
  intros recipe values rows kact output_view aview bview rows' kact' output_view' aview' bview'
    [R [K [Av [Bv O]]]] [R' [K' [Av' [Bv' O']]]].
  rewrite R in R';rewrite K in K';rewrite Av in Av';rewrite Bv in Bv';rewrite O in O'.
  injection R' as R';injection K' as K';injection Av' as Av';injection Bv' as Bv';injection O' as O'.
  repeat split;[lia|lia|congruence|congruence|congruence].
Qed.

Lemma sg_pipeline_plan_premises : forall target component plan recipe,
  sg_pipeline_plan target component=Some (plan,recipe) ->
  let session:=pipeline_session _ component in let original:=source_api_native_origin target session in
  exists sites function,
  sg_native_plan_of (Some original) (tc_pipeline_bits target)
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan /\
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session)
    (stage_source _ _ _ _ _ (pipeline_handle _ component))=Some sites /\
  sg_check_recipe function=Some recipe.
Proof.
  intros target component plan recipe Planned session original;unfold sg_pipeline_plan in Planned.
  destruct (contract_native_bound_plan _ _ _ _) as [sites|] eqn:Sites;[|discriminate].
  destruct (normalized_single_function _) as [function|];[|discriminate].
  destruct (sg_native_plan_of _ _ _ _ _) as [found|] eqn:Selected;[|discriminate].
  destruct (sg_check_recipe function) as [checked|] eqn:Recipe;[|discriminate].
  injection Planned as <- <-.
  exists sites,function;split;[first [exact Selected|reflexivity]|split;[first [exact Sites|reflexivity]|first [exact Recipe|reflexivity]]].
Qed.

Theorem sg_mixed_stage_sound_at : forall params,sg_profile_admissible params -> forall native target component plan recipe,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  sg_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_sound target (sg_mixed_stage_at params native target component plan recipe).
Proof.
  intros params Admissible native target component plan recipe Conforming Responds Planned values entries result Caller Cond Result.
  destruct (sg_pipeline_plan_premises _ _ _ _ Planned) as [sites [function [Selected [Sites Recipe]]]].
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct (source_api_split_tf32_refinement_views_at params Admissible target (pipeline_session _ component) _ sites _ function plan values entries native
    Conforming Responds Selected Sites Input recipe Recipe)
    as [rows [kact [output_view [aview [bview [allocation [final
      [RowsAt [CountAt [AAt [BAt [OAt [Execute [Present [Final RefMachine]]]]]]]]]]]]]]].
  destruct (mma_words_split_ok_two _ _ _ _ _ _ _ Cond AAt BAt) as [AN BN].
  destruct (RefMachine AN BN) as [_ Maximal].
  cbn [sg_mixed_stage_at mixed_stage_result] in Result.
  destruct Result as [rows' [kact' [output_view' [aview' [bview' [allocation' [actions [state
    [Views [Present' [Run [Maximal' Equal]]]]]]]]]]]].
  destruct (sg_stage_views_unique _ _ _ _ _ _ _ _ _ _ _ _ (conj RowsAt (conj CountAt (conj AAt (conj BAt OAt)))) Views)
    as [-> [-> [-> [-> ->]]]].
  rewrite Present in Present';injection Present' as <-.
  destruct (pipeline_component_source_execution _ _ _ _ _ Caller Execute) as [source [Outcome Source]].
  exists source;split;[exact Outcome|split].
  - exists rows,kact,output_view,aview,bview,allocation,(sg_published_word state).
    split;[exact (conj RowsAt (conj CountAt (conj AAt (conj BAt OAt))))|split;[exact Present|split;[|split;[exact Equal|]]]].
    + eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact Source|].
      eapply byte_memory_equiv_trans;[apply caller_result_equiv;exact Final|].
      apply tc_stage_memory_caller_result;exact Present.
    + intros idx Idx r c.
      destruct (Maximal actions state Run Maximal') as [_ Related].
      destruct (Related idx Idx) as [v [Log Within]].
      unfold sg_published_word;rewrite Log;exact Within.
  - eapply memory_initialized_extension_trans;[apply tc_stage_memory_extension;[exact Present|intros;apply encode_integer_valid]|].
    apply initialized_extension_equiv,byte_memory_equiv_sym;exact Equal.
Qed.
Theorem sg_mixed_stage_sound : forall native target component plan recipe,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  sg_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_sound target (sg_mixed_stage native target component plan recipe).
Proof. exact (sg_mixed_stage_sound_at _ a100_sg_profile_admissible). Qed.
Theorem sg_mixed_stage_progress_at : forall params,sg_profile_admissible params -> forall native target component plan recipe,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  sg_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_progress target (sg_mixed_stage_at params native target component plan recipe).
Proof.
  intros params Admissible native target component plan recipe Conforming Responds Planned values entries Caller Cond.
  destruct (sg_pipeline_plan_premises _ _ _ _ Planned) as [sites [function [Selected [Sites Recipe]]]].
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct (source_api_split_tf32_refinement_views_at params Admissible target (pipeline_session _ component) _ sites _ function plan values entries native
    Conforming Responds Selected Sites Input recipe Recipe)
    as [rows [kact [output_view [aview [bview [allocation [final
      [RowsAt [CountAt [AAt [BAt [OAt [_ [Present [_ RefMachine]]]]]]]]]]]]]]].
  destruct (mma_words_split_ok_two _ _ _ _ _ _ _ Cond AAt BAt) as [AN BN].
  destruct (RefMachine AN BN) as [Exists _].
  destruct Exists as [actions [state [Run Finished]]].
  destruct (sg_native_plan_requires_recipe _ _ _ _ _ _ Selected)
    as [_ [_ [_ [_ [_ [_ [_ [_ [gridz [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [GridPositive [GridIs _]]]]]]]]]]]]]]]]]]]]]]]]]].
  eexists;exists rows,kact,output_view,aview,bview,allocation,actions,state.
  split;[exact (conj RowsAt (conj CountAt (conj AAt (conj BAt OAt))))|split;[exact Present|split;[exact Run|split]]].
  - apply sg_finished_maximal;[rewrite GridIs;lia|exact Finished].
  - apply byte_memory_equiv_refl.
Qed.
Theorem sg_mixed_stage_progress : forall native target component plan recipe,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  sg_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_progress target (sg_mixed_stage native target component plan recipe).
Proof. exact (sg_mixed_stage_progress_at _ a100_sg_profile_admissible). Qed.

(** ** The 2D/3D TF32 convolution stage (#443), bias-free.
    [source_api_tf32_conv_refinement_views] is [source_api_tf32_conv_refinement]
    with the caller views fixed at the recipe's positions; without a bias the
    epilogue is the identity and the (unused) bias view is the input view. *)
(** The same refinement for every base plan ([tg_base_plan_of]): the plan of the guarded machine of a stage,
    and the base plan of a pre-rounded stage ([tp_native_plan_of]). *)
Theorem source_api_tf32_conv_refinement_views_base_at : forall params,tc_profile_admissible params -> forall target (session:source_session target) bits sites source function plan values
  entries native,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  let original:=source_api_native_origin target session in
  tg_base_plan_of (Some original) bits (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session))
    sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  forall recipe,tg_check_recipe function=Some recipe -> tg_bias (tgr_shape recipe)=false ->
  let s:=tgp_shape plan in let g:=tgp_geometry plan in let grid:=tgp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview allocation final,
  nth_error values (tgr_rows_position recipe)=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  argument_view values (tgr_input_position recipe)=Some xview /\
  argument_view values (tgr_weight_position recipe)=Some wview /\
  argument_view values (tgr_output_position recipe)=Some output_view /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (tg_value_payload s cfg context memory xview wview xview) (seq 0 (rows*tg_out_plane s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  (exists actions state,tg_run native s g rows grid w x x actions tg_initial state /\ tg_finished s g rows grid state) /\
  (forall actions state,tg_run native s g rows grid w x x actions tg_initial state ->
    (forall action next,~tg_step native s g rows grid w x x action state next) ->
    tg_finished s g rows grid state /\ tg_outputs_related_at params s cfg context memory xview wview xview rows state).
Proof.
  intros params Admissible target session bits sites source function plan values entries native Conforming Responds original Selected BoundPlan Input
    recipe Given NoBias s g grid cfg context memory.
  destruct (tg_base_plan_requires_recipe _ _ _ _ _ _ Selected)
    as [actual [found [Origin [Bits [Found [Matches [Flag [ShapeIs [GeometryIs [block [gridz [input_extent [weight_extent
      [output_extent [bias_extent [Dimensions [Block [GridPositive [GridIs [InputExtent [WeightExtent [OutputExtent [BiasExtent
      Site]]]]]]]]]]]]]]]]]]]]]]].
  injection Origin as <-.
  rewrite Given in Found;injection Found as Same;subst found;rename Given into Recipe.
  fold s in ShapeIs;clearbody s;subst s.
  fold g in GeometryIs.
  destruct (tg_check_recipe_sound _ _ Recipe) as [Decoded SourceRecipe].
  destruct (tg_source_recipe_sound _ _ _ _ _ _ _ _ _ SourceRecipe)
    as [Described [Ids [SourceShape [SourceChecked [InputPosition [WeightPosition [OutputPosition [RowsPosition [Views
      [RowsAt BiasPosition]]]]]]]]]].
  set (syntax:=tgr_syntax recipe) in *;set (ids:=tgr_ids recipe) in *;set (s:=tgr_shape recipe) in *;assert (SIs:tgr_shape recipe=s) by reflexivity;clearbody s.
  pose proof (tg_source_checkb_sound _ _ _ SourceChecked) as Facts.
  pose proof (tg_shape_validb_facts _ (tgf_shape _ _ _ Facts)) as Shape.
  pose proof (tg_select_geometry_valid _ _ _ GeometryIs) as GeometryValid.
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
  (* Views; without a bias the bias view is the input view. *)
  rewrite SameParameters in Flag;apply wf_noalias_mask_selected in Flag.
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment InputView) as [xview [Hx _]].
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment WeightView) as [wview [Hw _]].
  assert (Hb:tg_bias s=true -> argument_environment arguments (tgi_bias ids)=Some (FloatingMemrefBinding Binary32 xview))
    by (rewrite NoBias;intros X;discriminate X).
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment OutputView) as [output_view [ViewBound _]].
  destruct (wf_position_from_sound _ _ _ _ OutputPosition) as [_ [out_type ViewAt]];rewrite Nat.sub_0_r in ViewAt.
  destruct (ParameterEnvironment _ _ _ ViewAt) as [view_binding [ViewValue ViewKnown]].
  rewrite ViewBound in ViewKnown;injection ViewKnown as <-.
  assert (Output:argument_view values (tgr_output_position recipe)=Some output_view)
    by (unfold argument_view;rewrite ViewValue;reflexivity).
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
    output_view xview wview xview rows budget [] final Contract Flag ParameterEnvironment Output ContextChecked Hx Hw Hb RowsKnown
    ltac:(lia) Sizes Run) as [_ [allocation [Present Bytes]]].
  set (n:=Z.to_nat rows).
  assert (Seq:Z.to_nat (rows*Z.of_nat (tg_out_plane s))=(n*tg_out_plane s)%nat) by (unfold n;lia).
  rewrite Seq in Bytes.
  assert (InputArgument:argument_view values (tgr_input_position recipe)=Some xview).
  { destruct (wf_position_from_sound _ _ _ _ InputPosition) as [_ [in_type InputAt]];rewrite Nat.sub_0_r in InputAt.
    destruct (ParameterEnvironment _ _ _ InputAt) as [input_binding [InputValue InputKnown]].
    rewrite Hx in InputKnown;injection InputKnown as <-;unfold argument_view;rewrite InputValue;reflexivity. }
  assert (WeightArgument:argument_view values (tgr_weight_position recipe)=Some wview).
  { destruct (wf_position_from_sound _ _ _ _ WeightPosition) as [_ [weight_type WeightAt]];rewrite Nat.sub_0_r in WeightAt.
    destruct (ParameterEnvironment _ _ _ WeightAt) as [weight_binding [WeightValue WeightKnown]].
    rewrite Hw in WeightKnown;injection WeightKnown as <-;unfold argument_view;rewrite WeightValue;reflexivity. }
  pose proof RowsValue as RowsArgument.
  replace rows with (Z.of_nat n) in RowsArgument by (unfold n;lia).
  exists n,output_view,xview,wview,allocation,final.
  split;[exact RowsArgument|split;[exact InputArgument|split;[exact WeightArgument|split;[exact Output|]]]].
  split;[exact Execute|split;[exact Present|split]].
  { rewrite <-(tg_reference_cells_ext (tg_source_payload ids s cfg context memory xview wview xview)
      (tg_value_payload s cfg context memory xview wview xview)).
    - exact Bytes.
    - intros o _;unfold tg_source_payload,tg_value_payload,tg_value_word;f_equal.
      exact (tg_source_word_value syntax ids s cfg context memory xview wview xview o Facts). }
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
Theorem source_api_tf32_conv_refinement_views_at : forall params,tc_profile_admissible params -> forall target (session:source_session target) bits sites source function plan values
  entries native,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  let original:=source_api_native_origin target session in
  tg_native_plan_of (Some original) bits (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session))
    sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  forall recipe,tg_check_recipe function=Some recipe -> tg_bias (tgr_shape recipe)=false ->
  let s:=tgp_shape plan in let g:=tgp_geometry plan in let grid:=tgp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview allocation final,
  nth_error values (tgr_rows_position recipe)=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  argument_view values (tgr_input_position recipe)=Some xview /\
  argument_view values (tgr_weight_position recipe)=Some wview /\
  argument_view values (tgr_output_position recipe)=Some output_view /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (tg_value_payload s cfg context memory xview wview xview) (seq 0 (rows*tg_out_plane s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  (exists actions state,tg_run native s g rows grid w x x actions tg_initial state /\ tg_finished s g rows grid state) /\
  (forall actions state,tg_run native s g rows grid w x x actions tg_initial state ->
    (forall action next,~tg_step native s g rows grid w x x action state next) ->
    tg_finished s g rows grid state /\ tg_outputs_related_at params s cfg context memory xview wview xview rows state).
Proof.
  intros params Admissible target session bits sites source function plan values entries native Conforming Responds original Selected.
  exact (source_api_tf32_conv_refinement_views_base_at params Admissible target session bits sites source function plan values entries native
    Conforming Responds (tg_native_plan_some_base _ _ _ _ _ _ Selected)).
Qed.
Theorem source_api_tf32_conv_refinement_views : forall target (session:source_session target) bits sites source function plan values
  entries native,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  let original:=source_api_native_origin target session in
  tg_native_plan_of (Some original) bits (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session))
    sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  forall recipe,tg_check_recipe function=Some recipe -> tg_bias (tgr_shape recipe)=false ->
  let s:=tgp_shape plan in let g:=tgp_geometry plan in let grid:=tgp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview allocation final,
  nth_error values (tgr_rows_position recipe)=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  argument_view values (tgr_input_position recipe)=Some xview /\
  argument_view values (tgr_weight_position recipe)=Some wview /\
  argument_view values (tgr_output_position recipe)=Some output_view /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (tg_value_payload s cfg context memory xview wview xview) (seq 0 (rows*tg_out_plane s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  (exists actions state,tg_run native s g rows grid w x x actions tg_initial state /\ tg_finished s g rows grid state) /\
  (forall actions state,tg_run native s g rows grid w x x actions tg_initial state ->
    (forall action next,~tg_step native s g rows grid w x x action state next) ->
    tg_finished s g rows grid state /\ tg_outputs_related s cfg context memory xview wview xview rows state).
Proof. exact (source_api_tf32_conv_refinement_views_at _ a100_tc_profile_admissible). Qed.

Lemma tg_finished_maximal : forall native s g rows grid w x e state,
  (0<grid)%nat -> tg_finished s g rows grid state ->
  forall action next,~tg_step native s g rows grid w x e action state next.
Proof.
  intros native s g rows grid w x e state Grid Finished action next Step.
  inversion Step as [bid0 state0 value Bid Tile Values];subst;rename action into bid.
  pose proof (Finished bid Bid) as Count.
  set (c:=tg_progress state bid) in *.
  unfold tc_block_tile in Tile.
  assert (Less:(c<tg_block_count s g rows grid bid)%nat).
  { unfold tg_block_count;destruct (Nat.ltb_spec bid (tg_tiles s g rows));[|lia].
    apply (Nat.lt_le_trans _ ((c*grid+grid)/grid));[rewrite (Nat.div_add_l c grid grid) by lia;rewrite Nat.div_same by lia;lia|].
    apply Nat.Div0.div_le_mono;lia. }
  lia.
Qed.

Definition tg_published_word (state:tg_state) idx := match tc_log_word (tg_log state) idx with Some v=>v | None=>0%Z end.
Definition tg_stage_views (recipe:tg_recipe) values rows output_view xview wview :=
  nth_error values (tgr_rows_position recipe)=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  argument_view values (tgr_input_position recipe)=Some xview /\
  argument_view values (tgr_weight_position recipe)=Some wview /\
  argument_view values (tgr_output_position recipe)=Some output_view.
(** Result: a maximal run of the convolution machine (no bias; the epilogue words are unused). *)
Definition tg_stage_result native target (plan:tg_print_plan) recipe values entries result : Prop :=
  let s:=tgp_shape plan in let g:=tgp_geometry plan in let grid:=tgp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview allocation actions state,
  tg_stage_views recipe values rows output_view xview wview /\
  memory (view_allocation output_view)=Some allocation /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  tg_run native s g rows grid w x x actions tg_initial state /\
  (forall action next,~tg_step native s g rows grid w x x action state next) /\
  byte_memory_equiv result (tc_stage_memory memory output_view allocation (rows*tg_out_plane s)
    (fun idx=>encode_integer (config_byte_order cfg) Store32 (tg_published_word state idx))).
(** Relation: every published word is within [tg_output_budget] of the source chain of its output. *)
Definition tg_stage_relation target (plan:tg_print_plan) recipe values entries source result : Prop :=
  let s:=tgp_shape plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview allocation (published:nat->Z),
  tg_stage_views recipe values rows output_view xview wview /\
  memory (view_allocation output_view)=Some allocation /\
  byte_memory_equiv source (tc_stage_memory memory output_view allocation (rows*tg_out_plane s)
    (tg_value_payload s cfg context memory xview wview xview)) /\
  byte_memory_equiv result (tc_stage_memory memory output_view allocation (rows*tg_out_plane s)
    (fun idx=>encode_integer (config_byte_order cfg) Store32 (published idx))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  forall idx,(idx<rows*tg_out_plane s)%nat ->
    let r:=(idx/tg_out_plane s)%nat in let b:=(r/tg_out_channels s)%nat in let oc:=(r mod tg_out_channels s)%nat in
    let j:=(idx mod tg_out_plane s)%nat in
    tc_output_related (tg_output_budget s w x b oc j) (tg_source_chain s w x b oc j) (published idx).

Definition tg_mixed_stage native target (component:source_pipeline_component target) plan recipe : mixed_pipeline_stage target :=
  {|mixed_stage_component:=component;mixed_stage_result:=tg_stage_result native target plan recipe;
    mixed_stage_relation:=tg_stage_relation target plan recipe;
    mixed_stage_condition:=fun _ _=>True|}.

Definition tg_stage_relation_at params target (plan:tg_print_plan) recipe values entries source result : Prop :=
  let s:=tgp_shape plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview allocation (published:nat->Z),
  tg_stage_views recipe values rows output_view xview wview /\
  memory (view_allocation output_view)=Some allocation /\
  byte_memory_equiv source (tc_stage_memory memory output_view allocation (rows*tg_out_plane s)
    (tg_value_payload s cfg context memory xview wview xview)) /\
  byte_memory_equiv result (tc_stage_memory memory output_view allocation (rows*tg_out_plane s)
    (fun idx=>encode_integer (config_byte_order cfg) Store32 (published idx))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  forall idx,(idx<rows*tg_out_plane s)%nat ->
    let r:=(idx/tg_out_plane s)%nat in let b:=(r/tg_out_channels s)%nat in let oc:=(r mod tg_out_channels s)%nat in
    let j:=(idx mod tg_out_plane s)%nat in
    tc_output_related (tg_output_budget_at params s w x b oc j) (tg_source_chain s w x b oc j) (published idx).
Definition tg_mixed_stage_at params native target (component:source_pipeline_component target) plan recipe : mixed_pipeline_stage target :=
  {|mixed_stage_component:=component;mixed_stage_result:=tg_stage_result native target plan recipe;
    mixed_stage_relation:=tg_stage_relation_at params target plan recipe;
    mixed_stage_condition:=fun _ _=>True|}.
Lemma tg_stage_views_unique : forall recipe values rows output_view xview wview rows' output_view' xview' wview',
  tg_stage_views recipe values rows output_view xview wview ->
  tg_stage_views recipe values rows' output_view' xview' wview' ->
  rows'=rows /\ output_view'=output_view /\ xview'=xview /\ wview'=wview.
Proof.
  intros recipe values rows output_view xview wview rows' output_view' xview' wview' [R [X [W O]]] [R' [X' [W' O']]].
  rewrite R in R';rewrite X in X';rewrite W in W';rewrite O in O'.
  injection R' as R';injection X' as X';injection W' as W';injection O' as O'.
  repeat split;[lia|congruence|congruence|congruence].
Qed.

Lemma tg_pipeline_plan_premises : forall target component plan recipe,
  tg_pipeline_plan target component=Some (plan,recipe) ->
  let session:=pipeline_session _ component in let original:=source_api_native_origin target session in
  exists sites function,
  tg_native_plan_of (Some original) (tc_pipeline_bits target)
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan /\
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session)
    (stage_source _ _ _ _ _ (pipeline_handle _ component))=Some sites /\
  tg_check_recipe function=Some recipe.
Proof.
  intros target component plan recipe Planned session original;unfold tg_pipeline_plan in Planned.
  destruct (contract_native_bound_plan _ _ _ _) as [sites|] eqn:Sites;[|discriminate].
  destruct (normalized_single_function _) as [function|];[|discriminate].
  destruct (tg_native_plan_of _ _ _ _ _) as [found|] eqn:Selected;[|discriminate].
  destruct (tg_check_recipe function) as [checked|] eqn:Recipe;[|discriminate].
  injection Planned as <- <-.
  exists sites,function;split;[first [exact Selected|reflexivity]|split;[first [exact Sites|reflexivity]|first [exact Recipe|reflexivity]]].
Qed.

(** Without a bias the published word is the chain itself. *)
Lemma tg_outputs_related_chain : forall s cfg context memory xview wview rows state,
  tg_bias s=false -> tg_outputs_related s cfg context memory xview wview xview rows state ->
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  forall idx,(idx<rows*tg_out_plane s)%nat ->
    let r:=(idx/tg_out_plane s)%nat in let b:=(r/tg_out_channels s)%nat in let oc:=(r mod tg_out_channels s)%nat in
    let j:=(idx mod tg_out_plane s)%nat in
    tc_output_related (tg_output_budget s w x b oc j) (tg_source_chain s w x b oc j) (tg_published_word state idx).
Proof.
  intros s cfg context memory xview wview rows state NoBias Related w x idx Idx r b oc j.
  destruct (Related idx Idx) as [v [Log [chain [Epilogue Within]]]].
  unfold tg_published_word;rewrite Log,Epilogue;unfold tg_epilogue;rewrite NoBias;exact Within.
Qed.
Lemma tg_outputs_related_chain_at : forall params s cfg context memory xview wview rows state,
  tg_bias s=false -> tg_outputs_related_at params s cfg context memory xview wview xview rows state ->
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  forall idx,(idx<rows*tg_out_plane s)%nat ->
    let r:=(idx/tg_out_plane s)%nat in let b:=(r/tg_out_channels s)%nat in let oc:=(r mod tg_out_channels s)%nat in
    let j:=(idx mod tg_out_plane s)%nat in
    tc_output_related (tg_output_budget_at params s w x b oc j) (tg_source_chain s w x b oc j) (tg_published_word state idx).
Proof.
  intros params s cfg context memory xview wview rows state NoBias Related w x idx Idx r b oc j.
  destruct (Related idx Idx) as [v [Log [chain [Epilogue Within]]]].
  unfold tg_published_word;rewrite Log,Epilogue;unfold tg_epilogue;rewrite NoBias;exact Within.
Qed.

Lemma tg_pipeline_plan_no_bias : forall target component plan recipe,
  tg_pipeline_plan target component=Some (plan,recipe) -> tg_bias (tgr_shape recipe)=false -> tg_bias (tgp_shape plan)=false.
Proof.
  intros target component plan recipe Planned NoBias.
  destruct (tg_pipeline_plan_premises _ _ _ _ Planned) as [sites [function [Selected [_ Recipe]]]].
  destruct (tg_native_plan_requires_recipe _ _ _ _ _ _ Selected)
    as [_ [found [_ [_ [Found [_ [_ [ShapeIs _]]]]]]]].
  rewrite Recipe in Found;injection Found as <-;rewrite ShapeIs;exact NoBias.
Qed.

Theorem tg_mixed_stage_sound_at : forall params,tc_profile_admissible params -> forall native target component plan recipe,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  tg_pipeline_plan target component=Some (plan,recipe) -> tg_bias (tgr_shape recipe)=false ->
  mixed_stage_sound target (tg_mixed_stage_at params native target component plan recipe).
Proof.
  intros params Admissible native target component plan recipe Conforming Responds Planned NoBias values entries result Caller Cond Result.
  pose proof (tg_pipeline_plan_no_bias _ _ _ _ Planned NoBias) as PlanNoBias.
  destruct (tg_pipeline_plan_premises _ _ _ _ Planned) as [sites [function [Selected [Sites Recipe]]]].
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct (source_api_tf32_conv_refinement_views_at params Admissible target (pipeline_session _ component) _ sites _ function plan values entries native
    Conforming Responds Selected Sites Input recipe Recipe NoBias)
    as [rows [output_view [xview [wview [allocation [final [RowsAt [XAt [WAt [OAt [Execute [Present [Final RefMachine]]]]]]]]]]]]].
  cbv zeta in RefMachine;destruct RefMachine as [_ Maximal].
cbn [tg_mixed_stage_at mixed_stage_result] in Result.
  destruct Result as [rows' [output_view' [xview' [wview' [allocation' [actions [state [Views [Present' [Run [Maximal' Equal]]]]]]]]]]].
  destruct (tg_stage_views_unique _ _ _ _ _ _ _ _ _ _ (conj RowsAt (conj XAt (conj WAt OAt))) Views) as [-> [-> [-> ->]]].
  rewrite Present in Present';injection Present' as <-.
  destruct (pipeline_component_source_execution _ _ _ _ _ Caller Execute) as [source [Outcome Source]].
  exists source;split;[exact Outcome|split].
  - exists rows,output_view,xview,wview,allocation,(tg_published_word state).
    split;[exact (conj RowsAt (conj XAt (conj WAt OAt)))|split;[exact Present|split;[|split;[exact Equal|]]]].
    + eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact Source|].
      eapply byte_memory_equiv_trans;[apply caller_result_equiv;exact Final|].
      apply tc_stage_memory_caller_result;exact Present.
    + destruct (Maximal actions state Run Maximal') as [_ Related].
      exact (tg_outputs_related_chain_at params _ _ _ _ _ _ _ _ PlanNoBias Related).
  - eapply memory_initialized_extension_trans;[apply tc_stage_memory_extension;[exact Present|intros;apply encode_integer_valid]|].
    apply initialized_extension_equiv,byte_memory_equiv_sym;exact Equal.
Qed.
Theorem tg_mixed_stage_sound : forall native target component plan recipe,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  tg_pipeline_plan target component=Some (plan,recipe) -> tg_bias (tgr_shape recipe)=false ->
  mixed_stage_sound target (tg_mixed_stage native target component plan recipe).
Proof. exact (tg_mixed_stage_sound_at _ a100_tc_profile_admissible). Qed.
Theorem tg_mixed_stage_progress_at : forall params,tc_profile_admissible params -> forall native target component plan recipe,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  tg_pipeline_plan target component=Some (plan,recipe) -> tg_bias (tgr_shape recipe)=false ->
  mixed_stage_progress target (tg_mixed_stage_at params native target component plan recipe).
Proof.
  intros params Admissible native target component plan recipe Conforming Responds Planned NoBias values entries Caller Cond.
  destruct (tg_pipeline_plan_premises _ _ _ _ Planned) as [sites [function [Selected [Sites Recipe]]]].
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct (source_api_tf32_conv_refinement_views_at params Admissible target (pipeline_session _ component) _ sites _ function plan values entries native
    Conforming Responds Selected Sites Input recipe Recipe NoBias)
    as [rows [output_view [xview [wview [allocation [final [RowsAt [XAt [WAt [OAt [_ [Present [_ RefMachine]]]]]]]]]]]]].
  cbv zeta in RefMachine;destruct RefMachine as [Exists _].
  destruct Exists as [actions [state [Run Finished]]].
  destruct (tg_native_plan_requires_recipe _ _ _ _ _ _ Selected)
    as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [gridz [_ [_ [_ [_ [_ [_ [GridPositive [GridIs _]]]]]]]]]]]]]]]]]]].
  eexists;exists rows,output_view,xview,wview,allocation,actions,state.
  split;[exact (conj RowsAt (conj XAt (conj WAt OAt)))|split;[exact Present|split;[exact Run|split]]].
  - apply tg_finished_maximal;[rewrite GridIs;lia|exact Finished].
  - apply byte_memory_equiv_refl.
Qed.
Theorem tg_mixed_stage_progress : forall native target component plan recipe,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  tg_pipeline_plan target component=Some (plan,recipe) -> tg_bias (tgr_shape recipe)=false ->
  mixed_stage_progress target (tg_mixed_stage native target component plan recipe).
Proof. exact (tg_mixed_stage_progress_at _ a100_tc_profile_admissible). Qed.

(** ** The row-run TF32 convolution stage under value premises (#470).
    [source_api_tf32_row_conv_refinement_views] is [source_api_tf32_conv_refinement_views] for the row-run plan
    (emit/Tf32RowConvPrinter.v): the guarded machine on the [tr_geometry] tiles. The stage's kernel is guard-free;
    its declared semantics ([tr_mixed_stage]):
    - Result: the publication of a machine state over the first [rows*OP] output words; when the value
      premises hold on the memory the stage reads, that state is a maximal run of the guard-free machine
      ([Tf32ConvUnguarded]), or for a stage that requested packed tiles ([tr_pipeline_packed], #534) of the packed
      machine ([Tf32ConvPacked]).
      Without the premises the stage claims only that frame.
    - Relation ([tr_stage_relation]): when the premises hold, [tg_stage_relation] (every published word within
      [tg_output_budget] of its source chain, nothing else changed).
    A pipeline chain therefore relates this stage's outputs to the source chain on the memory it read whenever the
    premises hold there, for example when an exact stage copied every premised word from premised caller words. *)
Theorem source_api_tf32_row_conv_refinement_views_at : forall params,tc_profile_admissible params -> forall target (session:source_session target) premises bits sites source function plan
  values entries native,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  let original:=source_api_native_origin target session in
  tr_native_plan_of premises (Some original) bits
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  forall recipe,tg_check_recipe function=Some recipe -> tg_bias (tgr_shape recipe)=false ->
  let s:=tgp_shape plan in let g:=tgp_geometry plan in let grid:=tgp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview allocation final,
  nth_error values (tgr_rows_position recipe)=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  argument_view values (tgr_input_position recipe)=Some xview /\
  argument_view values (tgr_weight_position recipe)=Some wview /\
  argument_view values (tgr_output_position recipe)=Some output_view /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (tg_value_payload s cfg context memory xview wview xview) (seq 0 (rows*tg_out_plane s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  (exists actions state,tg_run native s g rows grid w x x actions tg_initial state /\ tg_finished s g rows grid state) /\
  (forall actions state,tg_run native s g rows grid w x x actions tg_initial state ->
    (forall action next,~tg_step native s g rows grid w x x action state next) ->
    tg_finished s g rows grid state /\ tg_outputs_related_at params s cfg context memory xview wview xview rows state).
Proof.
  intros params Admissible target session premises bits sites source function plan values entries native Conforming Responds original Selected BoundPlan
    Input recipe Given NoBias s g grid cfg context memory.
  destruct (tr_native_plan_requires_recipe _ _ _ _ _ _ _ Selected)
    as [actual [found [Origin [Bits [Found [Matches [Flag [ShapeIs [GeometryIs [block [gridz [input_extent [weight_extent
      [output_extent [bias_extent [Dimensions [Block [GridPositive [GridIs [InputExtent [WeightExtent [OutputExtent [BiasExtent
      Site]]]]]]]]]]]]]]]]]]]]]]].
  injection Origin as <-.
  rewrite Given in Found;injection Found as Same;subst found;rename Given into Recipe.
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
  (* Views; without a bias the bias view is the input view. *)
  rewrite SameParameters in Flag;apply wf_noalias_mask_selected in Flag.
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment InputView) as [xview [Hx _]].
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment WeightView) as [wview [Hw _]].
  assert (Hb:tg_bias s=true -> argument_environment arguments (tgi_bias ids)=Some (FloatingMemrefBinding Binary32 xview))
    by (rewrite NoBias;intros X;discriminate X).
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment OutputView) as [output_view [ViewBound _]].
  destruct (wf_position_from_sound _ _ _ _ OutputPosition) as [_ [out_type ViewAt]];rewrite Nat.sub_0_r in ViewAt.
  destruct (ParameterEnvironment _ _ _ ViewAt) as [view_binding [ViewValue ViewKnown]].
  rewrite ViewBound in ViewKnown;injection ViewKnown as <-.
  assert (Output:argument_view values (tgr_output_position recipe)=Some output_view)
    by (unfold argument_view;rewrite ViewValue;reflexivity).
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
    output_view xview wview xview rows budget [] final Contract Flag ParameterEnvironment Output ContextChecked Hx Hw Hb RowsKnown
    ltac:(lia) Sizes Run) as [_ [allocation [Present Bytes]]].
  set (n:=Z.to_nat rows).
  assert (Seq:Z.to_nat (rows*Z.of_nat (tg_out_plane s))=(n*tg_out_plane s)%nat) by (unfold n;lia).
  rewrite Seq in Bytes.
  assert (InputArgument:argument_view values (tgr_input_position recipe)=Some xview).
  { destruct (wf_position_from_sound _ _ _ _ InputPosition) as [_ [in_type InputAt]];rewrite Nat.sub_0_r in InputAt.
    destruct (ParameterEnvironment _ _ _ InputAt) as [input_binding [InputValue InputKnown]].
    rewrite Hx in InputKnown;injection InputKnown as <-;unfold argument_view;rewrite InputValue;reflexivity. }
  assert (WeightArgument:argument_view values (tgr_weight_position recipe)=Some wview).
  { destruct (wf_position_from_sound _ _ _ _ WeightPosition) as [_ [weight_type WeightAt]];rewrite Nat.sub_0_r in WeightAt.
    destruct (ParameterEnvironment _ _ _ WeightAt) as [weight_binding [WeightValue WeightKnown]].
    rewrite Hw in WeightKnown;injection WeightKnown as <-;unfold argument_view;rewrite WeightValue;reflexivity. }
  pose proof RowsValue as RowsArgument.
  replace rows with (Z.of_nat n) in RowsArgument by (unfold n;lia).
  exists n,output_view,xview,wview,allocation,final.
  split;[exact RowsArgument|split;[exact InputArgument|split;[exact WeightArgument|split;[exact Output|]]]].
  split;[exact Execute|split;[exact Present|split]].
  { rewrite <-(tg_reference_cells_ext (tg_source_payload ids s cfg context memory xview wview xview)
      (tg_value_payload s cfg context memory xview wview xview)).
    - exact Bytes.
    - intros o _;unfold tg_source_payload,tg_value_payload,tg_value_word;f_equal.
      exact (tg_source_word_value syntax ids s cfg context memory xview wview xview o Facts). }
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
Theorem source_api_tf32_row_conv_refinement_views : forall target (session:source_session target) premises bits sites source function plan
  values entries native,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  let original:=source_api_native_origin target session in
  tr_native_plan_of premises (Some original) bits
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  forall recipe,tg_check_recipe function=Some recipe -> tg_bias (tgr_shape recipe)=false ->
  let s:=tgp_shape plan in let g:=tgp_geometry plan in let grid:=tgp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview allocation final,
  nth_error values (tgr_rows_position recipe)=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  argument_view values (tgr_input_position recipe)=Some xview /\
  argument_view values (tgr_weight_position recipe)=Some wview /\
  argument_view values (tgr_output_position recipe)=Some output_view /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (tg_value_payload s cfg context memory xview wview xview) (seq 0 (rows*tg_out_plane s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  (exists actions state,tg_run native s g rows grid w x x actions tg_initial state /\ tg_finished s g rows grid state) /\
  (forall actions state,tg_run native s g rows grid w x x actions tg_initial state ->
    (forall action next,~tg_step native s g rows grid w x x action state next) ->
    tg_finished s g rows grid state /\ tg_outputs_related s cfg context memory xview wview xview rows state).
Proof. exact (source_api_tf32_row_conv_refinement_views_at _ a100_tc_profile_admissible). Qed.

Lemma tr_plan_index : forall target (session:source_session target) premises bits flags sites function plan,
  tr_native_plan_of premises (Some (source_api_native_origin target session)) bits flags sites function=Some plan ->
  source_contract_index target=Index64.
Proof.
  intros target session premises bits flags sites function plan Selected.
  destruct (tr_native_plan_requires_recipe _ _ _ _ _ _ _ Selected) as [actual [recipe [Origin [_ [_ [Matches _]]]]]].
  injection Origin as <-;unfold tg_origin_matchesb in Matches.
  destruct (subgroup_origin_index (source_api_native_origin target session)) eqn:Index;[discriminate|exact Index].
Qed.

Definition tr_premises_hold target premises values entries :=
  value_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values premises.
(** Result: the publication of a machine state; under the premises a maximal run of the guard-free machine, or of the
    packed machine for a stage that requested packed tiles (#534). *)
Definition tr_stage_result native target premises (packed:bool) (plan:tg_print_plan) recipe values entries result : Prop :=
  let s:=tgp_shape plan in let g:=tgp_geometry plan in let grid:=tgp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview allocation actions state,
  tg_stage_views recipe values rows output_view xview wview /\
  memory (view_allocation output_view)=Some allocation /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  (tr_premises_hold target premises values entries ->
    if packed then
      tgk_run native s g rows grid w x x actions tg_initial state /\
      (forall action next,~tgk_step native s g rows grid w x x action state next)
    else
      tg_run_native native s g rows grid w x x actions tg_initial state /\
      (forall action next,~tg_step_native native s g rows grid w x x action state next)) /\
  byte_memory_equiv result (tc_stage_memory memory output_view allocation (rows*tg_out_plane s)
    (fun idx=>encode_integer (config_byte_order cfg) Store32 (tg_published_word state idx))).
(** Relation: under the premises, the convolution stage relation. *)
Definition tr_stage_relation target premises (plan:tg_print_plan) recipe values entries source result : Prop :=
  tr_premises_hold target premises values entries -> tg_stage_relation target plan recipe values entries source result.
Definition tr_mixed_stage native target (component:source_pipeline_component target) premises plan recipe :
  mixed_pipeline_stage target :=
  {|mixed_stage_component:=component;
    mixed_stage_result:=tr_stage_result native target premises (tr_pipeline_packed target component) plan recipe;
    mixed_stage_relation:=tr_stage_relation target premises plan recipe;
    mixed_stage_condition:=mma_words_normal_at target [tgr_input_position recipe;tgr_weight_position recipe]|}.

Definition tr_stage_relation_at params target premises (plan:tg_print_plan) recipe values entries source result : Prop :=
  tr_premises_hold target premises values entries -> tg_stage_relation_at params target plan recipe values entries source result.
Definition tr_mixed_stage_at params native target (component:source_pipeline_component target) premises plan recipe :
  mixed_pipeline_stage target :=
  {|mixed_stage_component:=component;
    mixed_stage_result:=tr_stage_result native target premises (tr_pipeline_packed target component) plan recipe;
    mixed_stage_relation:=tr_stage_relation_at params target premises plan recipe;
    mixed_stage_condition:=mma_words_normal_at target [tgr_input_position recipe;tgr_weight_position recipe]|}.
Lemma tr_pipeline_plan_premises : forall target component premises plan recipe,
  tr_pipeline_plan target component premises=Some (plan,recipe) ->
  let session:=pipeline_session _ component in let original:=source_api_native_origin target session in
  exists sites function,
  tr_native_plan_of premises (Some original) (tc_pipeline_bits target)
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan /\
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session)
    (stage_source _ _ _ _ _ (pipeline_handle _ component))=Some sites /\
  tg_check_recipe function=Some recipe.
Proof.
  intros target component premises plan recipe Planned session original;unfold tr_pipeline_plan in Planned.
  destruct (contract_native_bound_plan _ _ _ _) as [sites|] eqn:Sites;[|discriminate].
  destruct (normalized_single_function _) as [function|];[|discriminate].
  destruct (tr_native_plan_of _ _ _ _ _ _) as [found|] eqn:Selected;[|discriminate].
  destruct (tg_check_recipe function) as [checked|] eqn:Recipe;[|discriminate].
  injection Planned as <- <-.
  exists sites,function;split;[first [exact Selected|reflexivity]|split;[first [exact Sites|reflexivity]|first [exact Recipe|reflexivity]]].
Qed.
Lemma tr_pipeline_plan_no_bias : forall target component premises plan recipe,
  tr_pipeline_plan target component premises=Some (plan,recipe) -> tg_bias (tgr_shape recipe)=false -> tg_bias (tgp_shape plan)=false.
Proof.
  intros target component premises plan recipe Planned NoBias.
  destruct (tr_pipeline_plan_premises _ _ _ _ _ Planned) as [sites [function [Selected [_ Recipe]]]].
  destruct (tr_native_plan_requires_recipe _ _ _ _ _ _ _ Selected) as [_ [found [_ [_ [Found [_ [_ [ShapeIs _]]]]]]]].
  rewrite Recipe in Found;injection Found as <-;rewrite ShapeIs;exact NoBias.
Qed.
(** Under the premises, the input and weight words of the stage are small. *)
Lemma tr_stage_words_small : forall target component premises plan recipe values entries xview wview,
  tr_pipeline_plan target component premises=Some (plan,recipe) ->
  tr_premises_hold target premises values entries ->
  argument_view values (tgr_input_position recipe)=Some xview -> argument_view values (tgr_weight_position recipe)=Some wview ->
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  tc_words_small (tc_view_words cfg context (listed_memory entries) xview) /\
  tc_words_small (tc_view_words cfg context (listed_memory entries) wview).
Proof.
  intros target component premises plan recipe values entries xview wview Planned Premises XAt WAt cfg context.
  destruct (tr_pipeline_plan_premises _ _ _ _ _ Planned) as [sites [function [Selected [_ Recipe]]]].
  pose proof (tr_native_plan_discharge _ _ _ _ _ _ _ Selected) as Discharge.
  unfold tg_premises_dischargeb in Discharge;rewrite Recipe in Discharge.
  apply Bool.andb_true_iff in Discharge as [InputCovered WeightCovered].
  unfold tr_premises_hold in Premises;rewrite (tr_plan_index _ _ _ _ _ _ _ _ Selected) in Premises.
  split;[exact (tg_premise_words_small _ _ _ _ _ _ _ Premises InputCovered XAt)|
    exact (tg_premise_words_small _ _ _ _ _ _ _ Premises WeightCovered WAt)].
Qed.

Theorem tr_mixed_stage_sound_at : forall params,tc_profile_admissible params -> forall native target component premises plan recipe,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  tr_pipeline_plan target component premises=Some (plan,recipe) -> tg_bias (tgr_shape recipe)=false ->
  mixed_stage_sound target (tr_mixed_stage_at params native target component premises plan recipe).
Proof.
  intros params Admissible native target component premises plan recipe Conforming Responds Planned NoBias values entries result Caller Cond Result.
  pose proof (tr_pipeline_plan_no_bias _ _ _ _ _ Planned NoBias) as PlanNoBias.
  destruct (tr_pipeline_plan_premises _ _ _ _ _ Planned) as [sites [function [Selected [Sites Recipe]]]].
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct (source_api_tf32_row_conv_refinement_views_at params Admissible target (pipeline_session _ component) premises _ sites _ function plan values
    entries native Conforming Responds Selected Sites Input recipe Recipe NoBias)
    as [rows [output_view [xview [wview [allocation [final [RowsAt [XAt [WAt [OAt [Execute [Present [Final RefMachine]]]]]]]]]]]]].
  destruct (mma_words_normal_two _ _ _ _ _ _ _ Cond XAt WAt) as [XN WN].
  cbv zeta in RefMachine;destruct RefMachine as [_ Maximal].
cbn [tr_mixed_stage_at mixed_stage_result] in Result.
  destruct Result as [rows' [output_view' [xview' [wview' [allocation' [actions [state [Views [Present' [Native Equal]]]]]]]]]].
  destruct (tg_stage_views_unique _ _ _ _ _ _ _ _ _ _ (conj RowsAt (conj XAt (conj WAt OAt))) Views) as [-> [-> [-> ->]]].
  rewrite Present in Present';injection Present' as <-.
  destruct (pipeline_component_source_execution _ _ _ _ _ Caller Execute) as [source [Outcome Source]].
  exists source;split;[exact Outcome|split].
  - intros Premises.
    destruct (tr_stage_words_small _ _ _ _ _ _ _ _ _ Planned Premises XAt WAt) as [X W].
    assert (Related:tg_outputs_related_at params (tgp_shape plan) (source_contract_memory target) (source_subgroup_context target)
      (listed_memory entries) xview wview xview rows state).
    { pose proof (Native Premises) as Machine;revert Machine.
      destruct (tr_pipeline_packed target component);intros [Run Stuck].
      - destruct (tr_native_plan_machine _ _ _ _ _ _ _ Selected) as [ShapeValid [GeometryValid GridPos]].
        assert (Valid:forall view,tc_words_valid (tc_view_words (source_contract_memory target) (source_subgroup_context target)
          (listed_memory entries) view)) by (intros view i;apply tc_load_word_valid).
        destruct (tgk_native_maximal_at params Admissible native _ _ _ _ _ _ _ ShapeValid GeometryValid GridPos Conforming Responds (Valid wview)
          (Valid xview) WN XN W X actions state Run Stuck) as [_ Packed].
        intros idx Idx;exact (Packed idx Idx).
      - destruct (Maximal actions state (proj2 (tg_run_discharged native _ _ _ _ _ _ _ W X WN XN _ _ _) Run)
          (fun action next Step=>Stuck action next (proj1 (tg_step_discharged native _ _ _ _ _ _ _ W X WN XN _ _ _) Step))) as [_ Rect].
        exact Rect. }
    exists rows,output_view,xview,wview,allocation,(tg_published_word state).
    split;[exact (conj RowsAt (conj XAt (conj WAt OAt)))|split;[exact Present|split;[|split;[exact Equal|]]]].
    + eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact Source|].
      eapply byte_memory_equiv_trans;[apply caller_result_equiv;exact Final|].
      apply tc_stage_memory_caller_result;exact Present.
    + exact (tg_outputs_related_chain_at params _ _ _ _ _ _ _ _ PlanNoBias Related).
  - eapply memory_initialized_extension_trans;[apply tc_stage_memory_extension;[exact Present|intros;apply encode_integer_valid]|].
    apply initialized_extension_equiv,byte_memory_equiv_sym;exact Equal.
Qed.
Theorem tr_mixed_stage_sound : forall native target component premises plan recipe,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  tr_pipeline_plan target component premises=Some (plan,recipe) -> tg_bias (tgr_shape recipe)=false ->
  mixed_stage_sound target (tr_mixed_stage native target component premises plan recipe).
Proof. exact (tr_mixed_stage_sound_at _ a100_tc_profile_admissible). Qed.
Theorem tr_mixed_stage_progress_at : forall params,tc_profile_admissible params -> forall native target component premises plan recipe,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  tr_pipeline_plan target component premises=Some (plan,recipe) -> tg_bias (tgr_shape recipe)=false ->
  mixed_stage_progress target (tr_mixed_stage_at params native target component premises plan recipe).
Proof.
  intros params Admissible native target component premises plan recipe Conforming Responds Planned NoBias values entries Caller Cond.
  destruct (tr_pipeline_plan_premises _ _ _ _ _ Planned) as [sites [function [Selected [Sites Recipe]]]].
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct (source_api_tf32_row_conv_refinement_views_at params Admissible target (pipeline_session _ component) premises _ sites _ function plan values
    entries native Conforming Responds Selected Sites Input recipe Recipe NoBias)
    as [rows [output_view [xview [wview [allocation [final [RowsAt [XAt [WAt [OAt [_ [Present [_ RefMachine]]]]]]]]]]]]].
  destruct (mma_words_normal_two _ _ _ _ _ _ _ Cond XAt WAt) as [XN WN].
  cbv zeta in RefMachine;destruct RefMachine as [Exists _].
  destruct (tr_native_plan_requires_recipe _ _ _ _ _ _ _ Selected)
    as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [gridz [_ [_ [_ [_ [_ [_ [GridPositive [GridIs _]]]]]]]]]]]]]]]]]]].
  assert (GridPos:(0<tgp_grid plan)%nat) by (rewrite GridIs;lia).
  destruct (tr_pipeline_packed target component) eqn:Packed.
  - (* The packed machine (#534): a finished run of the device, which is a packed run under the premises. *)
    destruct (tr_native_plan_machine _ _ _ _ _ _ _ Selected) as [ShapeValid [GeometryValid _]].
    assert (Valid:forall view,tc_words_valid (tc_view_words (source_contract_memory target) (source_subgroup_context target)
      (listed_memory entries) view)) by (intros view i;apply tc_load_word_valid).
    destruct (tgk_guarded_run_exists native _ _ rows _ _ _ (tc_view_words (source_contract_memory target)
      (source_subgroup_context target) (listed_memory entries) xview) ShapeValid GeometryValid GridPos params Admissible Conforming Responds
      (Valid wview) (Valid xview)) as [actions [state [Run Finished]]].
    eexists;exists rows,output_view,xview,wview,allocation,actions,state.
    split;[exact (conj RowsAt (conj XAt (conj WAt OAt)))|split;[exact Present|split]].
    + intros Premises;cbv zeta;rewrite ?Packed.
      destruct (tr_stage_words_small _ _ _ _ _ _ _ _ _ Planned Premises XAt WAt) as [X W].
      split;[eapply (tgk_run_discharged native _ _ _ _ _ _ _ W X WN XN);exact Run|].
      exact (tgk_finished_maximal native _ _ _ _ _ _ _ state GridPos Finished).
    + apply byte_memory_equiv_refl.
  - destruct Exists as [actions [state [Run Finished]]].
    eexists;exists rows,output_view,xview,wview,allocation,actions,state.
    split;[exact (conj RowsAt (conj XAt (conj WAt OAt)))|split;[exact Present|split]].
    + intros Premises;cbv zeta;rewrite ?Packed.
      destruct (tr_stage_words_small _ _ _ _ _ _ _ _ _ Planned Premises XAt WAt) as [X W].
      split;[eapply (tg_run_discharged native _ _ _ _ _ _ _ W X WN XN);exact Run|].
      intros action next Step.
      eapply (tg_finished_maximal native _ _ _ _ _ _ _ state GridPos Finished action next).
      eapply (tg_step_discharged native _ _ _ _ _ _ _ W X WN XN);exact Step.
    + apply byte_memory_equiv_refl.
Qed.
Theorem tr_mixed_stage_progress : forall native target component premises plan recipe,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  tr_pipeline_plan target component premises=Some (plan,recipe) -> tg_bias (tgr_shape recipe)=false ->
  mixed_stage_progress target (tr_mixed_stage native target component premises plan recipe).
Proof. exact (tr_mixed_stage_progress_at _ a100_tc_profile_admissible). Qed.

(** ** Direct windows under value premises.
    The source, geometry and budget are the guarded direct plan's. Under the
    premises, guard discharge relates the emitted guard-free machine to it. *)
Definition tn_mixed_stage native target (component:source_pipeline_component target) premises plan recipe :
  mixed_pipeline_stage target :=
  {|mixed_stage_component:=component;
    mixed_stage_result:=tr_stage_result native target premises false plan recipe;
    mixed_stage_relation:=tr_stage_relation target premises plan recipe;
    mixed_stage_condition:=mma_words_normal_at target [tgr_input_position recipe;tgr_weight_position recipe]|}.

Definition tn_mixed_stage_at params native target (component:source_pipeline_component target) premises plan recipe :
  mixed_pipeline_stage target :=
  {|mixed_stage_component:=component;
    mixed_stage_result:=tr_stage_result native target premises false plan recipe;
    mixed_stage_relation:=tr_stage_relation_at params target premises plan recipe;
    mixed_stage_condition:=mma_words_normal_at target [tgr_input_position recipe;tgr_weight_position recipe]|}.
Lemma tn_pipeline_plan_premises : forall target component premises plan recipe,
  tn_pipeline_plan target component premises=Some (plan,recipe) ->
  tg_pipeline_plan target component=Some (plan,recipe) /\
  exists sites function,
  tg_native_plan_of (Some (source_api_native_origin target (pipeline_session _ component))) (tc_pipeline_bits target)
    (native_noalias_mask (map snd (subgroup_origin_parameters (source_api_native_origin target (pipeline_session _ component))))
      (session_schema _ (pipeline_session _ component))) sites function=Some plan /\
  tg_check_recipe function=Some recipe /\ tg_premises_dischargeb premises function=true.
Proof.
  intros target component premises plan recipe Planned;unfold tn_pipeline_plan,tg_pipeline_plan in *.
  destruct (contract_native_bound_plan _ _ _ _) as [sites|] eqn:Sites;[|discriminate].
  destruct (normalized_single_function _) as [function|] eqn:Function;[|discriminate].
  set (original:=source_api_native_origin target (pipeline_session _ component)) in *.
  set (flags:=native_noalias_mask (map snd (subgroup_origin_parameters original))
    (session_schema _ (pipeline_session _ component))) in *.
  set (bits:=tc_pipeline_bits target) in *.
  destruct (tq_native_plan_of (Some original) bits flags sites function),
    (sg_native_plan_of (Some original) bits flags sites function),
    (tc_native_plan_of (Some original) bits flags sites function);try discriminate.
  destruct (tg_native_plan_of (Some original) bits flags sites function) as [found|] eqn:Selected;[|discriminate].
  destruct (tg_premised_plan_of premises (Some original) bits flags sites function) as [free|] eqn:Free;[|discriminate].
  destruct (tg_check_recipe function) as [checked|] eqn:Recipe;[|discriminate].
  destruct (_ || _);[|discriminate].
  injection Planned as <- <-;split;[reflexivity|].
  exists sites,function;split;[exact Selected|split;[exact Recipe|]].
  exact (proj1 (tg_premised_plan_base _ _ _ _ _ _ _ Free)).
Qed.

Lemma tn_stage_words_small : forall target component premises plan recipe values entries xview wview,
  tn_pipeline_plan target component premises=Some (plan,recipe) ->
  tr_premises_hold target premises values entries ->
  argument_view values (tgr_input_position recipe)=Some xview -> argument_view values (tgr_weight_position recipe)=Some wview ->
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  tc_words_small (tc_view_words cfg context (listed_memory entries) xview) /\
  tc_words_small (tc_view_words cfg context (listed_memory entries) wview).
Proof.
  intros target component premises plan recipe values entries xview wview Planned Premises XAt WAt cfg context.
  destruct (tn_pipeline_plan_premises _ _ _ _ _ Planned) as [_ [sites [function [Selected [Recipe Discharge]]]]].
  destruct (tg_native_plan_requires_recipe _ _ _ _ _ _ Selected)
    as [actual [found [Origin [_ [_ [Matches _]]]]]].
  injection Origin as <-;unfold tg_origin_matchesb in Matches.
  assert (Index:source_contract_index target=Index64).
  { destruct (subgroup_origin_index (source_api_native_origin target (pipeline_session _ component))) eqn:Index;
      [discriminate|exact Index]. }
  unfold tg_premises_dischargeb in Discharge;rewrite Recipe in Discharge.
  apply Bool.andb_true_iff in Discharge as [InputCovered WeightCovered].
  unfold tr_premises_hold in Premises;rewrite Index in Premises.
  split;[exact (tg_premise_words_small _ _ _ _ _ _ _ Premises InputCovered XAt)|
    exact (tg_premise_words_small _ _ _ _ _ _ _ Premises WeightCovered WAt)].
Qed.

Theorem tn_mixed_stage_sound_at : forall params,tc_profile_admissible params -> forall native target component premises plan recipe,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  tn_pipeline_plan target component premises=Some (plan,recipe) -> tg_bias (tgr_shape recipe)=false ->
  mixed_stage_sound target (tn_mixed_stage_at params native target component premises plan recipe).
Proof.
  intros params Admissible native target component premises plan recipe Conforming Responds Planned NoBias values entries result Caller Cond Result.
  pose proof (proj1 (tn_pipeline_plan_premises _ _ _ _ _ Planned)) as Base.
  pose proof (tg_pipeline_plan_no_bias _ _ _ _ Base NoBias) as PlanNoBias.
  destruct (tg_pipeline_plan_premises _ _ _ _ Base) as [sites [function [Selected [Sites Recipe]]]].
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct (source_api_tf32_conv_refinement_views_at params Admissible target (pipeline_session _ component) _ sites _ function plan values
    entries native Conforming Responds Selected Sites Input recipe Recipe NoBias)
    as [rows [output_view [xview [wview [allocation [final [RowsAt [XAt [WAt [OAt [Execute [Present [Final RefMachine]]]]]]]]]]]]].
  destruct (mma_words_normal_two _ _ _ _ _ _ _ Cond XAt WAt) as [XN WN].
  cbv zeta in RefMachine;destruct RefMachine as [_ Maximal].
cbn [tn_mixed_stage_at mixed_stage_result] in Result.
  destruct Result as [rows' [output_view' [xview' [wview' [allocation' [actions [state [Views [Present' [Native Equal]]]]]]]]]].
  destruct (tg_stage_views_unique _ _ _ _ _ _ _ _ _ _ (conj RowsAt (conj XAt (conj WAt OAt))) Views) as [-> [-> [-> ->]]].
  rewrite Present in Present';injection Present' as <-.
  destruct (pipeline_component_source_execution _ _ _ _ _ Caller Execute) as [source [Outcome Source]].
  exists source;split;[exact Outcome|split].
  - intros Premises.
    destruct (tn_stage_words_small _ _ _ _ _ _ _ _ _ Planned Premises XAt WAt) as [X W].
    destruct (Native Premises) as [Run Stuck].
    destruct (Maximal actions state (proj2 (tg_run_discharged native _ _ _ _ _ _ _ W X WN XN _ _ _) Run)
      (fun action next Step=>Stuck action next (proj1 (tg_step_discharged native _ _ _ _ _ _ _ W X WN XN _ _ _) Step))) as [_ Related].
    exists rows,output_view,xview,wview,allocation,(tg_published_word state).
    split;[exact (conj RowsAt (conj XAt (conj WAt OAt)))|split;[exact Present|split;[|split;[exact Equal|]]]].
    + eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact Source|].
      eapply byte_memory_equiv_trans;[apply caller_result_equiv;exact Final|].
      apply tc_stage_memory_caller_result;exact Present.
    + exact (tg_outputs_related_chain_at params _ _ _ _ _ _ _ _ PlanNoBias Related).
  - eapply memory_initialized_extension_trans;[apply tc_stage_memory_extension;[exact Present|intros;apply encode_integer_valid]|].
    apply initialized_extension_equiv,byte_memory_equiv_sym;exact Equal.
Qed.
Theorem tn_mixed_stage_sound : forall native target component premises plan recipe,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  tn_pipeline_plan target component premises=Some (plan,recipe) -> tg_bias (tgr_shape recipe)=false ->
  mixed_stage_sound target (tn_mixed_stage native target component premises plan recipe).
Proof. exact (tn_mixed_stage_sound_at _ a100_tc_profile_admissible). Qed.

Theorem tn_mixed_stage_progress_at : forall params,tc_profile_admissible params -> forall native target component premises plan recipe,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  tn_pipeline_plan target component premises=Some (plan,recipe) -> tg_bias (tgr_shape recipe)=false ->
  mixed_stage_progress target (tn_mixed_stage_at params native target component premises plan recipe).
Proof.
  intros params Admissible native target component premises plan recipe Conforming Responds Planned NoBias values entries Caller Cond.
  pose proof (proj1 (tn_pipeline_plan_premises _ _ _ _ _ Planned)) as Base.
  destruct (tg_pipeline_plan_premises _ _ _ _ Base) as [sites [function [Selected [Sites Recipe]]]].
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct (source_api_tf32_conv_refinement_views_at params Admissible target (pipeline_session _ component) _ sites _ function plan values entries native
    Conforming Responds Selected Sites Input recipe Recipe NoBias)
    as [rows [output_view [xview [wview [allocation [final [RowsAt [XAt [WAt [OAt [_ [Present [_ RefMachine]]]]]]]]]]]]].
  destruct (mma_words_normal_two _ _ _ _ _ _ _ Cond XAt WAt) as [XN WN].
  cbv zeta in RefMachine;destruct RefMachine as [Exists _].
  destruct Exists as [actions [state [Run Finished]]].
  destruct (tg_native_plan_requires_recipe _ _ _ _ _ _ Selected)
    as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [gridz [_ [_ [_ [_ [_ [_ [GridPositive [GridIs _]]]]]]]]]]]]]]]]]]].
  assert (GridPos:(0<tgp_grid plan)%nat) by (rewrite GridIs;lia).
  eexists;exists rows,output_view,xview,wview,allocation,actions,state.
  split;[exact (conj RowsAt (conj XAt (conj WAt OAt)))|split;[exact Present|split]].
  - intros Premises.
    destruct (tn_stage_words_small _ _ _ _ _ _ _ _ _ Planned Premises XAt WAt) as [X W].
    split;[eapply (tg_run_discharged native _ _ _ _ _ _ _ W X WN XN);exact Run|].
    intros action next Step.
    eapply (tg_finished_maximal native _ _ _ _ _ _ _ state GridPos Finished action next).
    eapply (tg_step_discharged native _ _ _ _ _ _ _ W X WN XN);exact Step.
  - apply byte_memory_equiv_refl.
Qed.
Theorem tn_mixed_stage_progress : forall native target component premises plan recipe,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  tn_pipeline_plan target component premises=Some (plan,recipe) -> tg_bias (tgr_shape recipe)=false ->
  mixed_stage_progress target (tn_mixed_stage native target component premises plan recipe).
Proof. exact (tn_mixed_stage_progress_at _ a100_tc_profile_admissible). Qed.

(** ** The row-run convolution with a general scalar epilogue under value premises
    (contraction.tf32_row_conv_epilogue, emit/Tf32RowConvEpiloguePrinter.v).
    Its declared semantics ([tre_mixed_stage]):
    - Result: the publication, at each of the first [rows*OP] outputs, of the source's epilogue applied to the
      machine's word of that output; when the value premises hold on the memory the stage reads, the machine state
      is a maximal run of the guard-free machine on the row-run tiles.
    - Relation ([tre_stage_relation]): when the premises hold, there are words [published], each the source chain
      of its output or within [tg_output_budget] of it, such that the source writes the epilogue of the source chain
      and the result writes the epilogue of [published], at every output; nothing else changed.
    This is the composition of the unfused pipeline's relations: the row-run stage, then the exact epilogue. *)
Definition tre_stage_result native target premises (plan:tre_print_plan) (recipe:tge_recipe) values entries result : Prop :=
  let s:=tgp_shape (trep_conv plan) in let g:=tgp_geometry (trep_conv plan) in let grid:=tgp_grid (trep_conv plan) in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  let word:=tge_recipe_word cfg context memory values s recipe in
  exists rows output_view xview wview allocation actions state,
  tg_stage_views (tger_conv recipe) values rows output_view xview wview /\
  memory (view_allocation output_view)=Some allocation /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  (tr_premises_hold target premises values entries ->
    tg_run_native native s g rows grid w x x actions tg_initial state /\
    (forall action next,~tg_step_native native s g rows grid w x x action state next)) /\
  byte_memory_equiv result (tc_stage_memory memory output_view allocation (rows*tg_out_plane s)
    (fun idx=>encode_integer (config_byte_order cfg) Store32 (word idx (tg_published_word state idx)))).
Definition tre_stage_relation target premises (plan:tre_print_plan) (recipe:tge_recipe) values entries source result : Prop :=
  tr_premises_hold target premises values entries ->
  let s:=tgp_shape (trep_conv plan) in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  let word:=tge_recipe_word cfg context memory values s recipe in
  exists rows output_view xview wview allocation (published:nat->Z),
  tg_stage_views (tger_conv recipe) values rows output_view xview wview /\
  memory (view_allocation output_view)=Some allocation /\
  byte_memory_equiv source (tc_stage_memory memory output_view allocation (rows*tg_out_plane s)
    (fun idx=>encode_integer (config_byte_order cfg) Store32 (word idx (tg_value_word s cfg context memory xview wview xview idx)))) /\
  byte_memory_equiv result (tc_stage_memory memory output_view allocation (rows*tg_out_plane s)
    (fun idx=>encode_integer (config_byte_order cfg) Store32 (word idx (published idx)))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  forall idx,(idx<rows*tg_out_plane s)%nat ->
    let r:=(idx/tg_out_plane s)%nat in let b:=(r/tg_out_channels s)%nat in let oc:=(r mod tg_out_channels s)%nat in
    let j:=(idx mod tg_out_plane s)%nat in
    tc_output_related (tg_output_budget s w x b oc j) (tg_source_chain s w x b oc j) (published idx).
Definition tre_mixed_stage native target (component:source_pipeline_component target) premises plan recipe :
  mixed_pipeline_stage target :=
  {|mixed_stage_component:=component;mixed_stage_result:=tre_stage_result native target premises plan recipe;
    mixed_stage_relation:=tre_stage_relation target premises plan recipe;
    mixed_stage_condition:=mma_words_normal_at target [tgr_input_position (tger_conv recipe);tgr_weight_position (tger_conv recipe)]|}.

(** The relation at a TF32 m16n8k8 profile: [tre_stage_relation] over [tg_output_budget_at params]; the A100
    relation is its A100 instance (#577). *)
Definition tre_stage_relation_at params target premises (plan:tre_print_plan) (recipe:tge_recipe) values entries source result :
    Prop :=
  tr_premises_hold target premises values entries ->
  let s:=tgp_shape (trep_conv plan) in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  let word:=tge_recipe_word cfg context memory values s recipe in
  exists rows output_view xview wview allocation (published:nat->Z),
  tg_stage_views (tger_conv recipe) values rows output_view xview wview /\
  memory (view_allocation output_view)=Some allocation /\
  byte_memory_equiv source (tc_stage_memory memory output_view allocation (rows*tg_out_plane s)
    (fun idx=>encode_integer (config_byte_order cfg) Store32 (word idx (tg_value_word s cfg context memory xview wview xview idx)))) /\
  byte_memory_equiv result (tc_stage_memory memory output_view allocation (rows*tg_out_plane s)
    (fun idx=>encode_integer (config_byte_order cfg) Store32 (word idx (published idx)))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  forall idx,(idx<rows*tg_out_plane s)%nat ->
    let r:=(idx/tg_out_plane s)%nat in let b:=(r/tg_out_channels s)%nat in let oc:=(r mod tg_out_channels s)%nat in
    let j:=(idx mod tg_out_plane s)%nat in
    tc_output_related (tg_output_budget_at params s w x b oc j) (tg_source_chain s w x b oc j) (published idx).
Definition tre_mixed_stage_at params native target (component:source_pipeline_component target) premises plan recipe :
    mixed_pipeline_stage target :=
  {|mixed_stage_component:=component;mixed_stage_result:=tre_stage_result native target premises plan recipe;
    mixed_stage_relation:=tre_stage_relation_at params target premises plan recipe;
    mixed_stage_condition:=mma_words_normal_at target [tgr_input_position (tger_conv recipe);tgr_weight_position (tger_conv recipe)]|}.

Lemma tre_pipeline_plan_premises : forall target component premises plan recipe,
  tre_pipeline_plan target component premises=Some (plan,recipe) ->
  let session:=pipeline_session _ component in let original:=source_api_native_origin target session in
  exists sites aligned function,
  tre_native_plan_of premises (Some original) (tc_pipeline_bits target)
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites aligned function=Some plan /\
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session)
    (stage_source _ _ _ _ _ (pipeline_handle _ component))=Some sites /\
  tge_check_recipe function=Some recipe.
Proof.
  intros target component premises plan recipe Planned session original;unfold tre_pipeline_plan in Planned.
  destruct (contract_native_bound_plan _ _ _ _) as [sites|] eqn:Sites;[|discriminate].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|] eqn:Aligned;[|discriminate].
  destruct (normalized_single_function _) as [function|];[|discriminate].
  destruct (tre_native_plan_of _ _ _ _ _ _ _) as [found|] eqn:Selected;[|discriminate].
  destruct (tge_check_recipe function) as [checked|] eqn:Recipe;[|discriminate].
  injection Planned as <- <-.
  exists sites,aligned,function;split;[first [exact Selected|reflexivity]|split;[first [exact Sites|reflexivity]|first [exact Recipe|reflexivity]]].
Qed.
Lemma tre_pipeline_plan_no_bias : forall target component premises plan recipe,
  tre_pipeline_plan target component premises=Some (plan,recipe) -> tg_bias (tgp_shape (trep_conv plan))=false.
Proof.
  intros target component premises plan recipe Planned.
  destruct (tre_pipeline_plan_premises _ _ _ _ _ Planned) as [sites [aligned [function [Selected [_ Recipe]]]]].
  destruct (tre_native_plan_requires_recipe _ _ _ _ _ _ _ _ Selected)
    as [_ [_ [found [_ [_ [Found [_ [_ [_ [ShapeIs _]]]]]]]]]].
  rewrite Recipe in Found;injection Found as <-;rewrite ShapeIs.
  exact (tge_check_recipe_no_bias _ _ Recipe).
Qed.
(** Under the premises, the input and weight words of the stage are small. *)
Lemma tre_stage_words_small : forall target component premises plan recipe values entries xview wview,
  tre_pipeline_plan target component premises=Some (plan,recipe) ->
  tr_premises_hold target premises values entries ->
  argument_view values (tgr_input_position (tger_conv recipe))=Some xview ->
  argument_view values (tgr_weight_position (tger_conv recipe))=Some wview ->
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  tc_words_small (tc_view_words cfg context (listed_memory entries) xview) /\
  tc_words_small (tc_view_words cfg context (listed_memory entries) wview).
Proof.
  intros target component premises plan recipe values entries xview wview Planned Premises XAt WAt cfg context.
  destruct (tre_pipeline_plan_premises _ _ _ _ _ Planned) as [sites [aligned [function [Selected [_ Recipe]]]]].
  destruct (tre_native_plan_discharge_words _ _ _ _ _ _ _ _ _ Selected Recipe) as [InputCovered WeightCovered].
  destruct (tre_native_plan_requires_recipe _ _ _ _ _ _ _ _ Selected) as [_ [actual [found [Origin [_ [Found [_ [Matches _]]]]]]]].
  rewrite Recipe in Found;injection Found as <-.
  injection Origin as <-;unfold tg_origin_matchesb in Matches.
  destruct (subgroup_origin_index _) eqn:Index;[discriminate|].
  unfold tr_premises_hold in Premises;change (source_contract_index target=Index64) in Index;rewrite Index in Premises.
  split;[exact (tg_premise_words_small _ _ _ _ _ _ _ Premises InputCovered XAt)|
    exact (tg_premise_words_small _ _ _ _ _ _ _ Premises WeightCovered WAt)].
Qed.

Theorem tre_mixed_stage_sound_at : forall params,tc_profile_admissible params -> forall native target component premises plan recipe,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  tre_pipeline_plan target component premises=Some (plan,recipe) ->
  mixed_stage_sound target (tre_mixed_stage_at params native target component premises plan recipe).
Proof.
  intros params Admissible native target component premises plan recipe Conforming Responds Planned values entries result Caller Cond Result.
  pose proof (tre_pipeline_plan_no_bias _ _ _ _ _ Planned) as PlanNoBias.
  destruct (tre_pipeline_plan_premises _ _ _ _ _ Planned) as [sites [aligned [function [Selected [Sites Recipe]]]]].
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct (source_api_tf32_row_conv_epilogue_refinement_views_at params Admissible target (pipeline_session _ component) premises _
    sites aligned _ function plan values entries native Conforming Responds Selected Sites Input recipe Recipe)
    as [rows [output_view [xview [wview [allocation [final [RowsAt [XAt [WAt [OAt [Execute [Present [Final RefMachine]]]]]]]]]]]]].
  destruct (mma_words_normal_two _ _ _ _ _ _ _ Cond XAt WAt) as [XN WN].
  cbv zeta in RefMachine;destruct RefMachine as [_ Maximal].
cbn [tre_mixed_stage_at mixed_stage_result] in Result.
  destruct Result as [rows' [output_view' [xview' [wview' [allocation' [actions [state [Views [Present' [Native Equal]]]]]]]]]].
  destruct (tg_stage_views_unique _ _ _ _ _ _ _ _ _ _ (conj RowsAt (conj XAt (conj WAt OAt))) Views) as [-> [-> [-> ->]]].
  rewrite Present in Present';injection Present' as <-.
  destruct (pipeline_component_source_execution _ _ _ _ _ Caller Execute) as [source [Outcome Source]].
  exists source;split;[exact Outcome|split].
  - intros Premises.
    destruct (tre_stage_words_small _ _ _ _ _ _ _ _ _ Planned Premises XAt WAt) as [X W].
    destruct (Native Premises) as [Run Stuck].
    destruct (Maximal actions state (proj2 (tg_run_discharged native _ _ _ _ _ _ _ W X WN XN _ _ _) Run)
      (fun action next Step=>Stuck action next (proj1 (tg_step_discharged native _ _ _ _ _ _ _ W X WN XN _ _ _) Step)))
      as [_ Related].
    exists rows,output_view,xview,wview,allocation,(tg_published_word state).
    split;[exact (conj RowsAt (conj XAt (conj WAt OAt)))|split;[exact Present|split;[|split;[exact Equal|]]]].
    + eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact Source|].
      eapply byte_memory_equiv_trans;[apply caller_result_equiv;exact Final|].
      apply tc_stage_memory_caller_result;exact Present.
    + exact (tg_outputs_related_chain_at params _ _ _ _ _ _ _ _ PlanNoBias Related).
  - eapply memory_initialized_extension_trans;[apply tc_stage_memory_extension;[exact Present|intros;apply encode_integer_valid]|].
    apply initialized_extension_equiv,byte_memory_equiv_sym;exact Equal.
Qed.
Theorem tre_mixed_stage_sound : forall native target component premises plan recipe,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  tre_pipeline_plan target component premises=Some (plan,recipe) ->
  mixed_stage_sound target (tre_mixed_stage native target component premises plan recipe).
Proof. exact (tre_mixed_stage_sound_at _ a100_tc_profile_admissible). Qed.
Theorem tre_mixed_stage_progress_at : forall params,tc_profile_admissible params -> forall native target component premises plan recipe,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  tre_pipeline_plan target component premises=Some (plan,recipe) ->
  mixed_stage_progress target (tre_mixed_stage_at params native target component premises plan recipe).
Proof.
  intros params Admissible native target component premises plan recipe Conforming Responds Planned values entries Caller Cond.
  destruct (tre_pipeline_plan_premises _ _ _ _ _ Planned) as [sites [aligned [function [Selected [Sites Recipe]]]]].
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct (source_api_tf32_row_conv_epilogue_refinement_views_at params Admissible target (pipeline_session _ component) premises _
    sites aligned _ function plan values entries native Conforming Responds Selected Sites Input recipe Recipe)
    as [rows [output_view [xview [wview [allocation [final [RowsAt [XAt [WAt [OAt [_ [Present [_ RefMachine]]]]]]]]]]]]].
  destruct (mma_words_normal_two _ _ _ _ _ _ _ Cond XAt WAt) as [XN WN].
  cbv zeta in RefMachine;destruct RefMachine as [Exists _].
  destruct (tre_native_plan_requires_recipe _ _ _ _ _ _ _ _ Selected)
    as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [gridz [_ [_ [_ [_ [_ [_ [GridPositive [GridIs _]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  assert (GridPos:(0<tgp_grid (trep_conv plan))%nat) by (rewrite GridIs;lia).
  destruct Exists as [actions [state [Run Finished]]].
  eexists;exists rows,output_view,xview,wview,allocation,actions,state.
  split;[exact (conj RowsAt (conj XAt (conj WAt OAt)))|split;[exact Present|split]].
  - intros Premises;cbv zeta.
    destruct (tre_stage_words_small _ _ _ _ _ _ _ _ _ Planned Premises XAt WAt) as [X W].
    split;[eapply (tg_run_discharged native _ _ _ _ _ _ _ W X WN XN);exact Run|].
    intros action next Step.
    eapply (tg_finished_maximal native _ _ _ _ _ _ _ state GridPos Finished action next).
    eapply (tg_step_discharged native _ _ _ _ _ _ _ W X WN XN);exact Step.
  - apply byte_memory_equiv_refl.
Qed.
Theorem tre_mixed_stage_progress : forall native target component premises plan recipe,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  tre_pipeline_plan target component premises=Some (plan,recipe) ->
  mixed_stage_progress target (tre_mixed_stage native target component premises plan recipe).
Proof. exact (tre_mixed_stage_progress_at _ a100_tc_profile_admissible). Qed.

(** ** The row-run convolution with a general scalar epilogue and a phase-interleaved store under value premises
    (contraction.tf32_row_conv_interleave, emit/Tf32RowConvInterleavePrinter.v).
    Its declared semantics ([tri_mixed_stage]):
    - Result: the publication, at the interleaved index [tgi_index_address idx] of each of the first [rows*OP]
      outputs [idx], of the source's epilogue applied to the machine's word of that output; when the value premises
      hold on the memory the stage reads, the machine state is a maximal run of the guard-free machine on the
      row-run tiles at the stage's persistent grid (any grid: the stage's source stays serial, and the grid is the
      pass's request).
    - Relation ([tri_stage_relation]): when the premises hold, the interleave is injective on the stage's outputs and
      there are words [published], each the source chain of its output or within [tg_output_budget] of it, such that
      the source writes the epilogue of the source chain and the result writes the epilogue of [published], each at
      its output's interleaved index; nothing else changed.
    This is the epilogue stage's relation ([tre_stage_relation]) with the store index replaced by a pure, injective
    index map: the composition of the unfused pipeline's relations (the row-run phase stage, then the exact
    epilogue and interleave pass). *)
Definition tgi_stage_memory (memory:byte_memory) output_view allocation count (address:nat->option Z) (payload:nat->list Z) :=
  subgroup_output_memory memory (view_allocation output_view) allocation
    (tgi_reference_cells payload address (rev (seq 0 count)) (allocation_cells allocation)).
Lemma tgi_reference_cells_initialized_extension : forall payload address outputs cells,
  (forall output,Forall byte_valid (payload output)) ->
  cells_initialized_extension cells (tgi_reference_cells payload address outputs cells).
Proof.
  intros payload address outputs cells Valid;induction outputs as [|output older IH];cbn [tgi_reference_cells].
  - intros a Initialized;exact Initialized.
  - intros a Initialized;destruct (address output);cbn [tgi_write_cells];
      [apply write_bytes_initialized_extension;[apply Valid|]|];apply IH;exact Initialized.
Qed.
Lemma tgi_stage_memory_extension : forall memory output_view allocation count address payload,
  memory (view_allocation output_view)=Some allocation -> (forall output,Forall byte_valid (payload output)) ->
  memory_initialized_extension memory (tgi_stage_memory memory output_view allocation count address payload).
Proof.
  intros memory output_view allocation count address payload Present Valid id.
  unfold tgi_stage_memory,subgroup_output_memory,replace_allocation.
  destruct (Nat.eqb id (view_allocation output_view)) eqn:Same.
  - apply Nat.eqb_eq in Same;subst id;rewrite Present;split;[reflexivity|].
    apply tgi_reference_cells_initialized_extension;exact Valid.
  - destruct (memory id);[split;[reflexivity|intros a Initialized;exact Initialized]|exact I].
Qed.
Lemma tgi_stage_memory_caller_result : forall values entries output_view allocation count address payload,
  listed_memory entries (view_allocation output_view)=Some allocation ->
  byte_memory_equiv (caller_result (serial_input values entries)
    (tgi_stage_memory (listed_memory entries) output_view allocation count address payload))
    (tgi_stage_memory (listed_memory entries) output_view allocation count address payload).
Proof.
  intros values entries output_view allocation count address payload Present id.
  unfold caller_result;cbn [serial_input input_caller].
  destruct (existsb (fun entry=>Nat.eqb id (entry_identity entry)) entries) eqn:Listed.
  - destruct (tgi_stage_memory _ _ _ _ _ _ id);[apply allocation_equiv_refl|exact I].
  - unfold tgi_stage_memory,subgroup_output_memory,replace_allocation.
    assert (Absent:forall other,listed_memory entries id=Some other -> False).
    { intros other Lookup.
      destruct (lookup_allocation_entry _ _ _ Lookup) as [entry [Member [Identity _]]].
      assert (existsb (fun entry=>Nat.eqb id (entry_identity entry)) entries=true)
        by (apply existsb_exists;exists entry;split;[exact Member|apply Nat.eqb_eq;symmetry;exact Identity]).
      congruence. }
    destruct (Nat.eqb id (view_allocation output_view)) eqn:Same.
    + apply Nat.eqb_eq in Same;subst id;exfalso;exact (Absent _ Present).
    + destruct (listed_memory entries id) as [other|] eqn:Lookup;[exfalso;exact (Absent _ eq_refl)|exact I].
Qed.

Definition tri_stage_result native target premises (plan:tri_print_plan) (recipe:tgi_recipe) values entries result : Prop :=
  let conv:=trep_conv (trip_epilogue plan) in
  let s:=tgp_shape conv in let g:=tgp_geometry conv in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  let word:=tge_recipe_word cfg context memory values s (tgir_epilogue recipe) in
  exists grid rows output_view xview wview allocation actions state,
  (0<grid)%nat /\ tg_stage_views (tger_conv (tgir_epilogue recipe)) values rows output_view xview wview /\
  memory (view_allocation output_view)=Some allocation /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  (tr_premises_hold target premises values entries ->
    tri_native_run (tgir_crop recipe) native s g rows grid w x x actions tg_initial state /\
    (forall action next,~tri_native_step (tgir_crop recipe) native s g rows grid w x x action state next)) /\
  byte_memory_equiv result (tgi_stage_memory memory output_view allocation (rows*tg_out_plane s)
    (tgi_index_address s (tgir_layout recipe) (tgir_crop recipe))
    (fun idx=>encode_integer (config_byte_order cfg) Store32 (word idx (tg_published_word state idx)))).
Definition tri_stage_relation_at params target premises (plan:tri_print_plan) (recipe:tgi_recipe) values entries source result :
    Prop :=
  tr_premises_hold target premises values entries ->
  let s:=tgp_shape (trep_conv (trip_epilogue plan)) in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  let word:=tge_recipe_word cfg context memory values s (tgir_epilogue recipe) in
  let address:=tgi_index_address s (tgir_layout recipe) (tgir_crop recipe) in
  exists rows output_view xview wview allocation (published:nat->Z),
  tg_stage_views (tger_conv (tgir_epilogue recipe)) values rows output_view xview wview /\
  memory (view_allocation output_view)=Some allocation /\
  (forall idx idx' addr,(idx<rows*tg_out_plane s)%nat -> (idx'<rows*tg_out_plane s)%nat -> address idx=Some addr -> address idx'=Some addr -> idx=idx') /\
  byte_memory_equiv source (tgi_stage_memory memory output_view allocation (rows*tg_out_plane s) address
    (fun idx=>encode_integer (config_byte_order cfg) Store32 (word idx (tg_value_word s cfg context memory xview wview xview idx)))) /\
  byte_memory_equiv result (tgi_stage_memory memory output_view allocation (rows*tg_out_plane s) address
    (fun idx=>encode_integer (config_byte_order cfg) Store32 (word idx (published idx)))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  forall idx,(idx<rows*tg_out_plane s)%nat ->
    let r:=(idx/tg_out_plane s)%nat in let b:=(r/tg_out_channels s)%nat in let oc:=(r mod tg_out_channels s)%nat in
    let j:=(idx mod tg_out_plane s)%nat in
    tc_output_related (tg_output_budget_at params s w x b oc j) (tg_source_chain s w x b oc j) (published idx).
(** The A100 relation is the A100 instance (#577). *)
Definition tri_stage_relation target premises plan recipe values entries source result : Prop :=
  tri_stage_relation_at a100_mma_tf32_envelope_parameters target premises plan recipe values entries source result.
Definition tri_mixed_stage native target (component:source_pipeline_component target) premises plan recipe :
  mixed_pipeline_stage target :=
  {|mixed_stage_component:=component;mixed_stage_result:=tri_stage_result native target premises plan recipe;
    mixed_stage_relation:=tri_stage_relation target premises plan recipe;
    mixed_stage_condition:=mma_words_normal_at target [tgr_input_position (tger_conv (tgir_epilogue recipe));tgr_weight_position (tger_conv (tgir_epilogue recipe))]|}.
Definition tri_mixed_stage_at params native target (component:source_pipeline_component target) premises plan recipe :
    mixed_pipeline_stage target :=
  {|mixed_stage_component:=component;mixed_stage_result:=tri_stage_result native target premises plan recipe;
    mixed_stage_relation:=tri_stage_relation_at params target premises plan recipe;
    mixed_stage_condition:=mma_words_normal_at target [tgr_input_position (tger_conv (tgir_epilogue recipe));tgr_weight_position (tger_conv (tgir_epilogue recipe))]|}.

Lemma tri_pipeline_plan_premises : forall target component premises plan recipe,
  tri_pipeline_plan target component premises=Some (plan,recipe) ->
  let session:=pipeline_session _ component in let original:=source_api_native_origin target session in
  exists sites function,
  tri_native_plan_of premises (Some original) (tc_pipeline_bits target)
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites 1%Z function=Some plan /\
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session)
    (stage_source _ _ _ _ _ (pipeline_handle _ component))=Some sites /\
  tgi_check_recipe function=Some recipe.
Proof.
  intros target component premises plan recipe Planned session original;unfold tri_pipeline_plan in Planned.
  destruct (contract_native_bound_plan _ _ _ _) as [sites|] eqn:Sites;[|discriminate].
  destruct (normalized_single_function _) as [function|];[|discriminate].
  destruct (tri_native_plan_of _ _ _ _ _ _) as [found|] eqn:Selected;[|discriminate].
  destruct (tgi_check_recipe function) as [checked|] eqn:Recipe;[|discriminate].
  injection Planned as <- <-.
  exists sites,function;split;[first [exact Selected|reflexivity]|split;[first [exact Sites|reflexivity]|first [exact Recipe|reflexivity]]].
Qed.
Lemma tri_pipeline_plan_no_bias : forall target component premises plan recipe,
  tri_pipeline_plan target component premises=Some (plan,recipe) -> tg_bias (tgp_shape (trep_conv (trip_epilogue plan)))=false.
Proof.
  intros target component premises plan recipe Planned.
  destruct (tri_pipeline_plan_premises _ _ _ _ _ Planned) as [sites [function [Selected [_ Recipe]]]].
  pose proof (tri_native_plan_requires_recipe _ _ _ _ _ _ _ _ Selected) as Requires;cbv zeta in Requires.
  destruct Requires as [_ [_ [found [_ [_ [Found [_ [_ [_ [ShapeIs _]]]]]]]]]].
  rewrite Recipe in Found;injection Found as <-;rewrite ShapeIs.
  exact (tgi_check_recipe_no_bias _ _ Recipe).
Qed.
(** Under the premises, the input and weight words of the stage are small. *)
Lemma tri_stage_words_small : forall target component premises plan recipe values entries xview wview,
  tri_pipeline_plan target component premises=Some (plan,recipe) ->
  tr_premises_hold target premises values entries ->
  argument_view values (tgr_input_position (tger_conv (tgir_epilogue recipe)))=Some xview ->
  argument_view values (tgr_weight_position (tger_conv (tgir_epilogue recipe)))=Some wview ->
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  tc_words_small (tc_view_words cfg context (listed_memory entries) xview) /\
  tc_words_small (tc_view_words cfg context (listed_memory entries) wview).
Proof.
  intros target component premises plan recipe values entries xview wview Planned Premises XAt WAt cfg context.
  destruct (tri_pipeline_plan_premises _ _ _ _ _ Planned) as [sites [function [Selected [_ Recipe]]]].
  destruct (tri_native_plan_discharge_words _ _ _ _ _ _ _ _ _ Selected Recipe) as [InputCovered WeightCovered].
  pose proof (tri_native_plan_requires_recipe _ _ _ _ _ _ _ _ Selected) as Requires;cbv zeta in Requires.
  destruct Requires as [_ [actual [found [Origin [_ [Found [_ [Matches _]]]]]]]].
  rewrite Recipe in Found;injection Found as <-.
  injection Origin as <-;unfold tg_origin_matchesb in Matches.
  destruct (subgroup_origin_index _) eqn:Index;[discriminate|].
  unfold tr_premises_hold in Premises;change (source_contract_index target=Index64) in Index;rewrite Index in Premises.
  split;[exact (tg_premise_words_small _ _ _ _ _ _ _ Premises InputCovered XAt)|
    exact (tg_premise_words_small _ _ _ _ _ _ _ Premises WeightCovered WAt)].
Qed.

Theorem tri_mixed_stage_sound_at : forall params,tc_profile_admissible params -> forall native target component premises plan recipe,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  tri_pipeline_plan target component premises=Some (plan,recipe) ->
  mixed_stage_sound target (tri_mixed_stage_at params native target component premises plan recipe).
Proof.
  intros params Admissible native target component premises plan recipe Conforming Responds Planned values entries result Caller Cond Result.
  pose proof (tri_pipeline_plan_no_bias _ _ _ _ _ Planned) as PlanNoBias.
  destruct (tri_pipeline_plan_premises _ _ _ _ _ Planned) as [sites [function [Selected [Sites Recipe]]]].
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct (source_api_tf32_row_conv_interleave_refinement_views_at params Admissible target (pipeline_session _ component) premises _
    sites _ _ function plan values entries native Conforming Responds Selected Sites Input recipe Recipe)
    as [rows [output_view [xview [wview [allocation [final [RowsAt [XAt [WAt [OAt [Execute [Present [Final
      [[LayoutValid CropValid] [_ Machine]]]]]]]]]]]]]]].
  cbn [tri_mixed_stage_at mixed_stage_result] in Result.
  destruct Result as [grid [rows' [output_view' [xview' [wview' [allocation' [actions [state [GridPos [Views [Present'
    [Native Equal]]]]]]]]]]]].
  destruct (mma_words_normal_two _ _ _ _ _ _ _ Cond XAt WAt) as [XN WN].
  destruct (Machine grid GridPos) as [_ Maximal].
  destruct (tg_stage_views_unique _ _ _ _ _ _ _ _ _ _ (conj RowsAt (conj XAt (conj WAt OAt))) Views) as [-> [-> [-> ->]]].
  rewrite Present in Present';injection Present' as <-.
  destruct (pipeline_component_source_execution _ _ _ _ _ Caller Execute) as [source [Outcome Source]].
  exists source;split;[exact Outcome|split].
  - intros Premises.
    destruct (tri_stage_words_small _ _ _ _ _ _ _ _ _ Planned Premises XAt WAt) as [X W].
    destruct (Native Premises) as [Run Stuck].
    assert (Related:tg_outputs_related_at params (tgp_shape (trep_conv (trip_epilogue plan))) (source_contract_memory target) (source_subgroup_context target) (listed_memory entries) xview wview xview rows state).
    { destruct (tgir_crop recipe); [apply (proj2 (Maximal actions state
        (proj2 (tgk_run_discharged native _ _ _ _ _ _ _ W X WN XN _ _ _) Run)
        (fun a n Step=>Stuck a n (proj1 (tgk_step_discharged native _ _ _ _ _ _ _ W X WN XN _ _ _) Step)))) |
        apply (proj2 (Maximal actions state (proj2 (tg_run_discharged native _ _ _ _ _ _ _ W X WN XN _ _ _) Run)
        (fun a n Step=>Stuck a n (proj1 (tg_step_discharged native _ _ _ _ _ _ _ W X WN XN _ _ _) Step))))]. }
    exists rows,output_view,xview,wview,allocation,(tg_published_word state).
    split;[exact (conj RowsAt (conj XAt (conj WAt OAt)))|split;[exact Present|split;[|split;[|split;[exact Equal|]]]]].
    + intros idx idx' addr _ _ First Second;exact (tri_index_address_injective _ _ _ _ _ _ LayoutValid CropValid First Second).
    + eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact Source|].
      eapply byte_memory_equiv_trans;[apply caller_result_equiv;exact Final|].
      apply tgi_stage_memory_caller_result;exact Present.
    + exact (tg_outputs_related_chain_at params _ _ _ _ _ _ _ _ PlanNoBias Related).
  - eapply memory_initialized_extension_trans;[apply tgi_stage_memory_extension;[exact Present|intros;apply encode_integer_valid]|].
    apply initialized_extension_equiv,byte_memory_equiv_sym;exact Equal.
Qed.
Theorem tri_mixed_stage_sound : forall native target component premises plan recipe,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  tri_pipeline_plan target component premises=Some (plan,recipe) ->
  mixed_stage_sound target (tri_mixed_stage native target component premises plan recipe).
Proof. exact (tri_mixed_stage_sound_at _ a100_tc_profile_admissible). Qed.
Theorem tri_mixed_stage_progress_at : forall params,tc_profile_admissible params -> forall native target component premises plan recipe,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  tri_pipeline_plan target component premises=Some (plan,recipe) ->
  mixed_stage_progress target (tri_mixed_stage_at params native target component premises plan recipe).
Proof.
  intros params Admissible native target component premises plan recipe Conforming Responds Planned values entries Caller Cond.
  destruct (tri_pipeline_plan_premises _ _ _ _ _ Planned) as [sites [function [Selected [Sites Recipe]]]].
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct (source_api_tf32_row_conv_interleave_refinement_views_at params Admissible target (pipeline_session _ component) premises _
    sites _ _ function plan values entries native Conforming Responds Selected Sites Input recipe Recipe)
    as [rows [output_view [xview [wview [allocation [final [RowsAt [XAt [WAt [OAt [_ [Present [_ [_ [_ Machine]]]]]]]]]]]]]]].
  assert (GridPos:(0<1)%nat) by lia.
  destruct (mma_words_normal_two _ _ _ _ _ _ _ Cond XAt WAt) as [XN WN].
  destruct (Machine 1%nat GridPos) as [Exists _].
  destruct Exists as [actions [state [Run Finished]]].
  eexists;exists 1%nat,rows,output_view,xview,wview,allocation,actions,state.
  split;[exact GridPos|].
  split;[exact (conj RowsAt (conj XAt (conj WAt OAt)))|split;[exact Present|split]].
  - intros Premises;cbv zeta.
    destruct (tri_stage_words_small _ _ _ _ _ _ _ _ _ Planned Premises XAt WAt) as [X W].
    destruct (tgir_crop recipe).
    + split;[apply (tgk_run_discharged native _ _ _ _ _ _ _ W X WN XN);exact Run|].
      exact (tgk_finished_maximal native _ _ _ _ _ _ _ state GridPos Finished).
    + split;[eapply (tg_run_discharged native _ _ _ _ _ _ _ W X WN XN);exact Run|].
      intros action next Step.
      eapply (tg_finished_maximal native _ _ _ _ _ _ _ state GridPos Finished action next).
      eapply (tg_step_discharged native _ _ _ _ _ _ _ W X WN XN);exact Step.
  - apply byte_memory_equiv_refl.
Qed.
Theorem tri_mixed_stage_progress : forall native target component premises plan recipe,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  tri_pipeline_plan target component premises=Some (plan,recipe) ->
  mixed_stage_progress target (tri_mixed_stage native target component premises plan recipe).
Proof. exact (tri_mixed_stage_progress_at _ a100_tc_profile_admissible). Qed.

(** ** The pre-rounded, flag-gated convolution stage (design G2).
    The stage's kernel is the flag-gated machine (spec/machine/Tf32ConvFlagged.v) over the base plan of
    [tp_native_plan_of]. Its declared semantics ([tp_mixed_stage]):
    - Result: the publication of a machine state over the first [rows*OP] output words; when the flagged
      premises hold on the memory the stage reads, that state is a maximal run of the flag-gated machine.
      Without the premises the stage claims only that frame.
    - Relation ([tp_stage_relation]): when the flagged premises hold, [tg_stage_relation] (every published
      word within [tg_output_budget] of its source chain over the words the stage read, nothing else changed).
    That the exact stage that writes the workspace establishes the flagged premises is not proved here: it is
    at the trust boundary, checked natively (bench/problems/kernelbench_conv_standard/tf32_prerounded.py). *)
Definition tp_premises_hold target flags values entries :=
  flag_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values flags.
Definition tp_stage_result native target flags (plan:tg_print_plan) recipe values entries result : Prop :=
  let s:=tgp_shape plan in let g:=tgp_geometry plan in let grid:=tgp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview allocation actions state,
  tg_stage_views recipe values rows output_view xview wview /\
  memory (view_allocation output_view)=Some allocation /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  (tp_premises_hold target flags values entries ->
    tf_run native s g rows grid w x x (tp_flag_w plan) (tp_flag_x plan) actions tg_initial state /\
    (forall action next,~tf_step native s g rows grid w x x (tp_flag_w plan) (tp_flag_x plan) action state next)) /\
  byte_memory_equiv result (tc_stage_memory memory output_view allocation (rows*tg_out_plane s)
    (fun idx=>encode_integer (config_byte_order cfg) Store32 (tg_published_word state idx))).
Definition tp_stage_relation target flags (plan:tg_print_plan) recipe values entries source result : Prop :=
  tp_premises_hold target flags values entries -> tg_stage_relation target plan recipe values entries source result.
Definition tp_mixed_stage native target (component:source_pipeline_component target) flags plan recipe :
  mixed_pipeline_stage target :=
  {|mixed_stage_component:=component;mixed_stage_result:=tp_stage_result native target flags plan recipe;
    mixed_stage_relation:=tp_stage_relation target flags plan recipe;
    mixed_stage_condition:=fun _ _=>True|}.
Definition tp_stage_relation_at params target flags (plan:tg_print_plan) recipe values entries source result : Prop :=
  tp_premises_hold target flags values entries -> tg_stage_relation_at params target plan recipe values entries source result.
Definition tp_mixed_stage_at params native target (component:source_pipeline_component target) flags plan recipe :
  mixed_pipeline_stage target :=
  {|mixed_stage_component:=component;mixed_stage_result:=tp_stage_result native target flags plan recipe;
    mixed_stage_relation:=tp_stage_relation_at params target flags plan recipe;
    mixed_stage_condition:=fun _ _=>True|}.

Lemma tp_pipeline_plan_premises : forall target component plan recipe,
  tp_pipeline_plan target component=Some (plan,recipe) ->
  let session:=pipeline_session _ component in let original:=source_api_native_origin target session in
  exists sites function,
  tp_native_plan_of (Some original) (tc_pipeline_bits target)
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan /\
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session)
    (stage_source _ _ _ _ _ (pipeline_handle _ component))=Some sites /\
  tg_check_recipe function=Some recipe.
Proof.
  intros target component plan recipe Planned session original;unfold tp_pipeline_plan in Planned.
  destruct (contract_native_bound_plan _ _ _ _) as [sites|] eqn:Sites;[|discriminate].
  destruct (normalized_single_function _) as [function|];[|discriminate].
  destruct (tp_native_plan_of _ _ _ _ _) as [found|] eqn:Selected;[|discriminate].
  destruct (tg_check_recipe function) as [checked|] eqn:Recipe;[|discriminate].
  injection Planned as <- <-.
  exists sites,function;split;[first [exact Selected|reflexivity]|split;[first [exact Sites|reflexivity]|first [exact Recipe|reflexivity]]].
Qed.
Lemma tp_plan_index : forall target (session:source_session target) bits flags sites function plan,
  tp_native_plan_of (Some (source_api_native_origin target session)) bits flags sites function=Some plan ->
  source_contract_index target=Index64.
Proof.
  intros target session bits flags sites function plan Selected.
  destruct (tp_native_plan_base _ _ _ _ _ _ Selected) as [_ [Base _]].
  destruct (tg_base_plan_requires_recipe _ _ _ _ _ _ Base) as [actual [recipe [Origin [_ [_ [Matches _]]]]]].
  injection Origin as <-;unfold tg_origin_matchesb in Matches.
  destruct (subgroup_origin_index (source_api_native_origin target session)) eqn:Index;[discriminate|exact Index].
Qed.
(** Under the flagged premises the set flags make every input and weight word of the stage a flagged word. *)
Lemma tp_stage_words_flagged : forall target component flags plan recipe values entries xview wview,
  tp_pipeline_plan target component=Some (plan,recipe) -> tp_flags_checkb flags plan recipe=true ->
  tp_premises_hold target flags values entries ->
  argument_view values (tgr_input_position recipe)=Some xview -> argument_view values (tgr_weight_position recipe)=Some wview ->
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let w:=tc_view_words cfg context (listed_memory entries) wview in let x:=tc_view_words cfg context (listed_memory entries) xview in
  tf_flaggedb w x (tp_flag_w plan) (tp_flag_x plan)=true -> tf_words_flagged w /\ tf_words_flagged x.
Proof.
  intros target component flags plan recipe values entries xview wview Planned Flags Premises XAt WAt cfg context w x Set_.
  destruct (tp_pipeline_plan_premises _ _ _ _ Planned) as [sites [function [Selected _]]].
  unfold tp_premises_hold in Premises;rewrite (tp_plan_index _ _ _ _ _ _ _ Selected) in Premises.
  unfold tp_flags_checkb in Flags.
  destruct flags as [|fx [|fw [|]]];try discriminate.
  repeat rewrite Bool.andb_true_iff in Flags;destruct Flags as [[[Ax Ix] Aw] Iw].
  apply Nat.eqb_eq in Ax,Aw;apply Z.eqb_eq in Ix,Iw.
  unfold flag_premises_valid in Premises;rewrite Forall_forall in Premises.
  unfold tf_flaggedb in Set_;apply Bool.andb_true_iff in Set_ as [Sw Sx].
  split.
  - apply (tf_premise_words _ _ _ values fw wview (Premises fw ltac:(right;left;reflexivity)));
      [rewrite Aw;exact WAt|rewrite Iw;lia|rewrite Iw,Nat2Z.id;exact Sw].
  - apply (tf_premise_words _ _ _ values fx xview (Premises fx ltac:(left;reflexivity)));
      [rewrite Ax;exact XAt|rewrite Ix;lia|rewrite Ix,Nat2Z.id;exact Sx].
Qed.
Lemma tp_pipeline_plan_no_bias : forall target component plan recipe,
  tp_pipeline_plan target component=Some (plan,recipe) -> tg_bias (tgp_shape plan)=false.
Proof.
  intros target component plan recipe Planned.
  destruct (tp_pipeline_plan_premises _ _ _ _ Planned) as [sites [function [Selected _]]].
  destruct (tp_native_plan_base _ _ _ _ _ _ Selected) as [_ [_ Class]].
  unfold tp_classb in Class;repeat rewrite Bool.andb_true_iff in Class.
  destruct Class as [[[[[[_ _] NoBias] _] _] _] _];apply Bool.negb_true_iff;exact NoBias.
Qed.

Theorem tp_mixed_stage_sound_at : forall params,tc_profile_admissible params -> forall native target component flags plan recipe,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  tp_pipeline_plan target component=Some (plan,recipe) -> tp_flags_checkb flags plan recipe=true -> tg_bias (tgr_shape recipe)=false ->
  mixed_stage_sound target (tp_mixed_stage_at params native target component flags plan recipe).
Proof.
  intros params Admissible native target component flags plan recipe Conforming Responds Planned Flags NoBias values entries result Caller Cond Result.
  pose proof (tp_pipeline_plan_no_bias _ _ _ _ Planned) as PlanNoBias.
  destruct (tp_pipeline_plan_premises _ _ _ _ Planned) as [sites [function [Selected [Sites Recipe]]]].
  destruct (tp_native_plan_base _ _ _ _ _ _ Selected) as [_ [Base _]].
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct (source_api_tf32_conv_refinement_views_base_at params Admissible target (pipeline_session _ component) _ sites _ function plan values
    entries native Conforming Responds Base Sites Input recipe Recipe NoBias)
    as [rows [output_view [xview [wview [allocation [final [RowsAt [XAt [WAt [OAt [Execute [Present [Final RefMachine]]]]]]]]]]]]].
  cbv zeta in RefMachine;destruct RefMachine as [_ Maximal].
cbn [tp_mixed_stage_at mixed_stage_result] in Result.
  destruct Result as [rows' [output_view' [xview' [wview' [allocation' [actions [state [Views [Present' [Machine Equal]]]]]]]]]].
  destruct (tg_stage_views_unique _ _ _ _ _ _ _ _ _ _ (conj RowsAt (conj XAt (conj WAt OAt))) Views) as [-> [-> [-> ->]]].
  rewrite Present in Present';injection Present' as <-.
  destruct (pipeline_component_source_execution _ _ _ _ _ Caller Execute) as [source [Outcome Source]].
  exists source;split;[exact Outcome|split].
  - intros Premises.
    pose proof (tp_stage_words_flagged _ _ _ _ _ _ _ _ _ Planned Flags Premises XAt WAt) as Words.
    destruct (Machine Premises) as [Run Stuck].
    destruct (Maximal actions state (proj1 (tf_run_iff native _ _ _ _ _ _ _ _ _ Words _ _ _) Run)
      (fun action next Step=>Stuck action next (proj2 (tf_step_iff native _ _ _ _ _ _ _ _ _ Words _ _ _) Step))) as [_ Related].
    exists rows,output_view,xview,wview,allocation,(tg_published_word state).
    split;[exact (conj RowsAt (conj XAt (conj WAt OAt)))|split;[exact Present|split;[|split;[exact Equal|]]]].
    + eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact Source|].
      eapply byte_memory_equiv_trans;[apply caller_result_equiv;exact Final|].
      apply tc_stage_memory_caller_result;exact Present.
    + exact (tg_outputs_related_chain_at params _ _ _ _ _ _ _ _ PlanNoBias Related).
  - eapply memory_initialized_extension_trans;[apply tc_stage_memory_extension;[exact Present|intros;apply encode_integer_valid]|].
    apply initialized_extension_equiv,byte_memory_equiv_sym;exact Equal.
Qed.
Theorem tp_mixed_stage_sound : forall native target component flags plan recipe,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  tp_pipeline_plan target component=Some (plan,recipe) -> tp_flags_checkb flags plan recipe=true -> tg_bias (tgr_shape recipe)=false ->
  mixed_stage_sound target (tp_mixed_stage native target component flags plan recipe).
Proof. exact (tp_mixed_stage_sound_at _ a100_tc_profile_admissible). Qed.
Theorem tp_mixed_stage_progress_at : forall params,tc_profile_admissible params -> forall native target component flags plan recipe,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  tp_pipeline_plan target component=Some (plan,recipe) -> tp_flags_checkb flags plan recipe=true -> tg_bias (tgr_shape recipe)=false ->
  mixed_stage_progress target (tp_mixed_stage_at params native target component flags plan recipe).
Proof.
  intros params Admissible native target component flags plan recipe Conforming Responds Planned Flags NoBias values entries Caller Cond.
  destruct (tp_pipeline_plan_premises _ _ _ _ Planned) as [sites [function [Selected [Sites Recipe]]]].
  destruct (tp_native_plan_base _ _ _ _ _ _ Selected) as [_ [Base _]].
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct (source_api_tf32_conv_refinement_views_base_at params Admissible target (pipeline_session _ component) _ sites _ function plan values
    entries native Conforming Responds Base Sites Input recipe Recipe NoBias)
    as [rows [output_view [xview [wview [allocation [final [RowsAt [XAt [WAt [OAt [_ [Present [_ RefMachine]]]]]]]]]]]]].
  cbv zeta in RefMachine;destruct RefMachine as [Exists _].
  destruct (tg_base_plan_requires_recipe _ _ _ _ _ _ Base)
    as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [gridz [_ [_ [_ [_ [_ [_ [GridPositive [GridIs _]]]]]]]]]]]]]]]]]]].
  assert (GridPos:(0<tgp_grid plan)%nat) by (rewrite GridIs;lia).
  destruct Exists as [actions [state [Run Finished]]].
  eexists;exists rows,output_view,xview,wview,allocation,actions,state.
  split;[exact (conj RowsAt (conj XAt (conj WAt OAt)))|split;[exact Present|split]].
  - intros Premises;cbv zeta.
    pose proof (tp_stage_words_flagged _ _ _ _ _ _ _ _ _ Planned Flags Premises XAt WAt) as Words.
    split;[apply (tf_run_iff native _ _ _ _ _ _ _ _ _ Words);exact Run|].
    intros action next Step.
    eapply (tg_finished_maximal native _ _ _ _ _ _ _ state GridPos Finished action next).
    apply (tf_step_iff native _ _ _ _ _ _ _ _ _ Words);exact Step.
  - apply byte_memory_equiv_refl.
Qed.
Theorem tp_mixed_stage_progress : forall native target component flags plan recipe,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  tp_pipeline_plan target component=Some (plan,recipe) -> tp_flags_checkb flags plan recipe=true -> tg_bias (tgr_shape recipe)=false ->
  mixed_stage_progress target (tp_mixed_stage native target component flags plan recipe).
Proof. exact (tp_mixed_stage_progress_at _ a100_tc_profile_admissible). Qed.

(** ** The strided transposed (phase) TF32 convolution stage (#496).
    [source_api_tf32_phase_conv_refinement_views] is
    [Tf32PhaseConvNativeRefinement.source_api_tf32_phase_conv_refinement] with the caller views fixed at the
    recipe's positions. The phase plan has no bias. Its declared semantics ([tq_mixed_stage]):
    - Result: a maximal run of the phase machine (spec/machine/Tf32PhaseConvContraction.v) on the stage caller,
      publishing the first [rows*OP] output words.
    - Relation ([tq_stage_relation]): every published word is the source chain of its output or within
      [tq_output_budget] of it, nothing else changed. *)
Theorem source_api_tf32_phase_conv_refinement_views_at : forall params,tc_profile_admissible params -> forall target (session:source_session target) bits sites source function plan
  values entries native,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  let original:=source_api_native_origin target session in
  tq_native_plan_of (Some original) bits (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session))
    sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  forall recipe,tq_check_recipe function=Some recipe ->
  let s:=tqp_shape plan in let g:=tqp_geometry plan in let grid:=tqp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview allocation final,
  nth_error values (tqr_rows_position recipe)=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  argument_view values (tqr_input_position recipe)=Some xview /\
  argument_view values (tqr_weight_position recipe)=Some wview /\
  argument_view values (tqr_output_position recipe)=Some output_view /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (tq_value_payload s cfg context memory xview wview) (seq 0 (rows*tq_out_plane s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  (exists actions state,tq_run native s g rows grid w x actions tg_initial state /\ tq_finished s g rows grid state) /\
  (forall actions state,tq_run native s g rows grid w x actions tg_initial state ->
    (forall action next,~tq_step native s g rows grid w x action state next) ->
    tq_finished s g rows grid state /\ tq_outputs_related_at params s cfg context memory xview wview rows state).
Proof.
  intros params Admissible target session bits sites source function plan values entries native Conforming Responds original Selected BoundPlan Input
    recipe Given s g grid cfg context memory.
  destruct (tq_native_plan_requires_recipe _ _ _ _ _ _ Selected)
    as [actual [found [Origin [Bits [Found [Matches [Flag [ShapeIs [GeometryIs [block [gridz [input_extent [weight_extent
      [output_extent [Dimensions [Block [GridPositive [GridIs [InputExtent [WeightExtent [OutputExtent Site]]]]]]]]]]]]]]]]]]]]].
  injection Origin as <-.
  rewrite Given in Found;injection Found as Same;subst found;rename Given into Recipe.
  fold s in ShapeIs;clearbody s;subst s.
  fold g in GeometryIs.
  destruct (tq_check_recipe_sound _ _ Recipe) as [Decoded SourceRecipe].
  destruct (tq_source_recipe_sound _ _ _ _ _ _ _ _ SourceRecipe)
    as [Described [Ids [SourceShape [SourceChecked [InputPosition [WeightPosition [OutputPosition [RowsPosition [Views
      RowsAt]]]]]]]]].
  set (syntax:=tqr_syntax recipe) in *;set (ids:=tqr_ids recipe) in *;set (s:=tqr_shape recipe) in *;assert (SIs:tqr_shape recipe=s) by reflexivity;clearbody s.
  pose proof (tq_source_checkb_sound _ _ _ SourceChecked) as Facts.
  pose proof (tq_shape_validb_facts _ (tqf_shape _ _ _ Facts)) as Shape.
  pose proof (tq_select_geometry_valid _ _ _ GeometryIs) as GeometryValid.
  unfold tg_views_checkb in Views;repeat rewrite Bool.andb_true_iff in Views.
  destruct Views as [[[[InputView WeightView] OutputView] _] ReadViews].
  cbn [tgi_base tq_load_ids tgi_has_bias] in InputView,WeightView,ReadViews.
  unfold tq_origin_matchesb in Matches.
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
  set (parameters:=decoded_function_parameters (tqr_decoded recipe)) in *.
  (* The caller bound on [rows]. *)
  apply existsb_exists in Site as [[[position identity] upper] [Member SiteChecked]].
  unfold tq_bound_siteb in SiteChecked;repeat rewrite Bool.andb_true_iff in SiteChecked.
  destruct SiteChecked as [[[[[[[SitePosition SiteIdentity] SitePositive] Covered] SizeBound] InputCovered] WeightCovered]
    BatchCovered].
  apply Nat.eqb_eq in SitePosition,SiteIdentity;subst position identity.
  unfold tq_sizes_boundb in SizeBound.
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
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment OutputView) as [output_view [ViewBound _]].
  destruct (wf_position_from_sound _ _ _ _ OutputPosition) as [_ [out_type ViewAt]];rewrite Nat.sub_0_r in ViewAt.
  destruct (ParameterEnvironment _ _ _ ViewAt) as [view_binding [ViewValue ViewKnown]].
  rewrite ViewBound in ViewKnown;injection ViewKnown as <-.
  assert (Output:argument_view values (tqr_output_position recipe)=Some output_view)
    by (unfold argument_view;rewrite ViewValue;reflexivity).
  (* Index sizes of the source and of the window axes. *)
  assert (Sizes:tq_source_sizes s rows).
  { unfold tq_source_sizes.
    assert (RowsIn:(rows*Z.of_nat (tq_in_channels s*tq_plane s)<=(upper-1)*Z.of_nat (tq_in_channels s*tq_plane s))%Z)
      by (apply Z.mul_le_mono_nonneg_r;lia).
    assert (RowsOut:(rows*Z.of_nat (tq_out_plane s)<=(upper-1)*Z.of_nat (tq_out_plane s))%Z)
      by (apply Z.mul_le_mono_nonneg_r;lia).
    set (A:=Z.of_nat (tq_in_channels s*tq_plane s)) in *;set (B:=Z.of_nat (tq_out_plane s)) in *.
    set (C:=(Z.of_nat (tq_out_channels s)*Z.of_nat (tq_terms s))%Z) in *.
    set (D:=(Z.of_nat (tq_terms s)*Z.of_nat (tq_plane s))%Z) in *.
    set (E:=(rows*A)%Z) in *;set (F:=((upper-1)*A)%Z) in *;set (G:=(rows*B)%Z) in *;set (H:=((upper-1)*B)%Z) in *.
    lia. }
  assert (Small:tq_axes_small s).
  { assert (0<=(upper-1)*Z.of_nat (tq_in_channels s*tq_plane s))%Z by (apply Z.mul_nonneg_nonneg;lia).
    assert (0<=(upper-1)*Z.of_nat (tq_out_plane s))%Z by (apply Z.mul_nonneg_nonneg;lia).
    assert (0<=Z.of_nat (tq_out_channels s)*Z.of_nat (tq_terms s))%Z by (apply Z.mul_nonneg_nonneg;lia).
    assert (0<=Z.of_nat (tq_terms s)*Z.of_nat (tq_plane s))%Z by (apply Z.mul_nonneg_nonneg;lia).
    unfold tq_axes_small;lia. }
  destruct (tq_source_kernel_bytes syntax ids s parameters (tqr_output_position recipe) cfg context Facts Small
    OutputView ReadViews (ex_intro _ out_type ViewAt) (argument_environment arguments) (session_schema _ session) values entries
    output_view xview wview rows budget [] final Contract Flag ParameterEnvironment Output ContextChecked Hx Hw RowsKnown
    ltac:(lia) Sizes Run) as [_ [allocation [Present Bytes]]].
  set (n:=Z.to_nat rows).
  assert (Seq:Z.to_nat (rows*Z.of_nat (tq_out_plane s))=(n*tq_out_plane s)%nat) by (unfold n;lia).
  rewrite Seq in Bytes.
  assert (InputArgument:argument_view values (tqr_input_position recipe)=Some xview).
  { destruct (wf_position_from_sound _ _ _ _ InputPosition) as [_ [in_type InputAt]];rewrite Nat.sub_0_r in InputAt.
    destruct (ParameterEnvironment _ _ _ InputAt) as [input_binding [InputValue InputKnown]].
    rewrite Hx in InputKnown;injection InputKnown as <-;unfold argument_view;rewrite InputValue;reflexivity. }
  assert (WeightArgument:argument_view values (tqr_weight_position recipe)=Some wview).
  { destruct (wf_position_from_sound _ _ _ _ WeightPosition) as [_ [weight_type WeightAt]];rewrite Nat.sub_0_r in WeightAt.
    destruct (ParameterEnvironment _ _ _ WeightAt) as [weight_binding [WeightValue WeightKnown]].
    rewrite Hw in WeightKnown;injection WeightKnown as <-;unfold argument_view;rewrite WeightValue;reflexivity. }
  pose proof RowsValue as RowsArgument.
  replace rows with (Z.of_nat n) in RowsArgument by (unfold n;lia).
  exists n,output_view,xview,wview,allocation,final.
  split;[exact RowsArgument|split;[exact InputArgument|split;[exact WeightArgument|split;[exact Output|]]]].
  split;[exact Execute|split;[exact Present|split]].
  { rewrite <-(tg_reference_cells_ext (tq_source_payload syntax ids s cfg context memory xview wview)
      (tq_value_payload s cfg context memory xview wview)).
    - exact Bytes.
    - intros o _;unfold tq_source_payload,tq_value_payload,tq_value_word;f_equal.
      exact (tq_source_word_value syntax ids s cfg context memory xview wview o Facts). }
  (* The machine. *)
  assert (Valid:forall view,tc_words_valid (tc_view_words cfg context memory view))
    by (intros view i;apply tc_load_word_valid).
  assert (ShapeValid:tq_shape_validb s=true) by exact (tqf_shape _ _ _ Facts).
  assert (GridPos:(0<grid)%nat) by (unfold grid;rewrite GridIs;lia).
  cbv zeta.
  split.
  - exact (tq_finished_run_exists native s g n grid _ _ ShapeValid GeometryValid GridPos params Admissible Conforming Responds (Valid wview)
      (Valid xview) tg_initial (tq_initial_inv native s g n grid _ _ GridPos)).
  - intros actions state Runs Maximal.
    pose proof (tq_run_inv_preserved native s g n grid _ _ ShapeValid GeometryValid GridPos actions tg_initial state
      (tq_initial_inv native s g n grid _ _ GridPos) Runs) as Inv.
    pose proof (tq_maximal_finished native s g n grid _ _ ShapeValid GeometryValid GridPos params Admissible Conforming Responds (Valid wview)
      (Valid xview) state Inv Maximal) as Done.
    split;[exact Done|].
    intros idx Idx r b oc j.
    exact (tq_finished_outputs_related_at params Admissible native s g n grid _ _ state Conforming ShapeValid GeometryValid GridPos (Valid wview)
      (Valid xview) Inv Done idx Idx).
Qed.
Theorem source_api_tf32_phase_conv_refinement_views : forall target (session:source_session target) bits sites source function plan
  values entries native,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  let original:=source_api_native_origin target session in
  tq_native_plan_of (Some original) bits (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session))
    sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  forall recipe,tq_check_recipe function=Some recipe ->
  let s:=tqp_shape plan in let g:=tqp_geometry plan in let grid:=tqp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview allocation final,
  nth_error values (tqr_rows_position recipe)=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  argument_view values (tqr_input_position recipe)=Some xview /\
  argument_view values (tqr_weight_position recipe)=Some wview /\
  argument_view values (tqr_output_position recipe)=Some output_view /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (tq_value_payload s cfg context memory xview wview) (seq 0 (rows*tq_out_plane s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  (exists actions state,tq_run native s g rows grid w x actions tg_initial state /\ tq_finished s g rows grid state) /\
  (forall actions state,tq_run native s g rows grid w x actions tg_initial state ->
    (forall action next,~tq_step native s g rows grid w x action state next) ->
    tq_finished s g rows grid state /\ tq_outputs_related s cfg context memory xview wview rows state).
Proof. exact (source_api_tf32_phase_conv_refinement_views_at _ a100_tc_profile_admissible). Qed.

Lemma tq_finished_maximal : forall native s g rows grid w x state,
  (0<grid)%nat -> tq_finished s g rows grid state ->
  forall action next,~tq_step native s g rows grid w x action state next.
Proof.
  intros native s g rows grid w x state Grid Finished action next Step.
  inversion Step as [bid0 state0 value Bid Tile Values];subst;rename action into bid.
  pose proof (Finished bid Bid) as Count.
  set (c:=tg_progress state bid) in *.
  unfold tc_block_tile in Tile.
  assert (Less:(c<tq_block_count s g rows grid bid)%nat).
  { unfold tq_block_count;destruct (Nat.ltb_spec bid (tq_tiles s g rows));[|lia].
    apply (Nat.lt_le_trans _ ((c*grid+grid)/grid));[rewrite (Nat.div_add_l c grid grid) by lia;rewrite Nat.div_same by lia;lia|].
    apply Nat.Div0.div_le_mono;lia. }
  lia.
Qed.

Definition tq_stage_views (recipe:tq_recipe) values rows output_view xview wview :=
  nth_error values (tqr_rows_position recipe)=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  argument_view values (tqr_input_position recipe)=Some xview /\
  argument_view values (tqr_weight_position recipe)=Some wview /\
  argument_view values (tqr_output_position recipe)=Some output_view.
(** Result: a maximal run of the phase machine. *)
Definition tq_stage_result native target (plan:tq_print_plan) recipe values entries result : Prop :=
  let s:=tqp_shape plan in let g:=tqp_geometry plan in let grid:=tqp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview allocation actions state,
  tq_stage_views recipe values rows output_view xview wview /\
  memory (view_allocation output_view)=Some allocation /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  tq_run native s g rows grid w x actions tg_initial state /\
  (forall action next,~tq_step native s g rows grid w x action state next) /\
  byte_memory_equiv result (tc_stage_memory memory output_view allocation (rows*tq_out_plane s)
    (fun idx=>encode_integer (config_byte_order cfg) Store32 (tg_published_word state idx))).
(** Relation: every published word is within [tq_output_budget] of the source chain of its output. *)
Definition tq_stage_relation target (plan:tq_print_plan) recipe values entries source result : Prop :=
  let s:=tqp_shape plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview allocation (published:nat->Z),
  tq_stage_views recipe values rows output_view xview wview /\
  memory (view_allocation output_view)=Some allocation /\
  byte_memory_equiv source (tc_stage_memory memory output_view allocation (rows*tq_out_plane s)
    (tq_value_payload s cfg context memory xview wview)) /\
  byte_memory_equiv result (tc_stage_memory memory output_view allocation (rows*tq_out_plane s)
    (fun idx=>encode_integer (config_byte_order cfg) Store32 (published idx))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  forall idx,(idx<rows*tq_out_plane s)%nat ->
    let r:=(idx/tq_out_plane s)%nat in let b:=(r/tq_out_channels s)%nat in let oc:=(r mod tq_out_channels s)%nat in
    let j:=(idx mod tq_out_plane s)%nat in
    tc_output_related (tq_output_budget s w x b oc j) (tq_source_chain s w x b oc j) (published idx).

Definition tq_mixed_stage native target (component:source_pipeline_component target) plan recipe : mixed_pipeline_stage target :=
  {|mixed_stage_component:=component;mixed_stage_result:=tq_stage_result native target plan recipe;
    mixed_stage_relation:=tq_stage_relation target plan recipe;
    mixed_stage_condition:=fun _ _=>True|}.

Definition tq_stage_relation_at params target (plan:tq_print_plan) recipe values entries source result : Prop :=
  let s:=tqp_shape plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview allocation (published:nat->Z),
  tq_stage_views recipe values rows output_view xview wview /\
  memory (view_allocation output_view)=Some allocation /\
  byte_memory_equiv source (tc_stage_memory memory output_view allocation (rows*tq_out_plane s)
    (tq_value_payload s cfg context memory xview wview)) /\
  byte_memory_equiv result (tc_stage_memory memory output_view allocation (rows*tq_out_plane s)
    (fun idx=>encode_integer (config_byte_order cfg) Store32 (published idx))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  forall idx,(idx<rows*tq_out_plane s)%nat ->
    let r:=(idx/tq_out_plane s)%nat in let b:=(r/tq_out_channels s)%nat in let oc:=(r mod tq_out_channels s)%nat in
    let j:=(idx mod tq_out_plane s)%nat in
    tc_output_related (tq_output_budget_at params s w x b oc j) (tq_source_chain s w x b oc j) (published idx).
Definition tq_mixed_stage_at params native target (component:source_pipeline_component target) plan recipe : mixed_pipeline_stage target :=
  {|mixed_stage_component:=component;mixed_stage_result:=tq_stage_result native target plan recipe;
    mixed_stage_relation:=tq_stage_relation_at params target plan recipe;
    mixed_stage_condition:=fun _ _=>True|}.
Lemma tq_stage_views_unique : forall recipe values rows output_view xview wview rows' output_view' xview' wview',
  tq_stage_views recipe values rows output_view xview wview ->
  tq_stage_views recipe values rows' output_view' xview' wview' ->
  rows'=rows /\ output_view'=output_view /\ xview'=xview /\ wview'=wview.
Proof.
  intros recipe values rows output_view xview wview rows' output_view' xview' wview' [R [X [W O]]] [R' [X' [W' O']]].
  rewrite R in R';rewrite X in X';rewrite W in W';rewrite O in O'.
  injection R' as R';injection X' as X';injection W' as W';injection O' as O'.
  repeat split;[lia|congruence|congruence|congruence].
Qed.

Lemma tq_pipeline_plan_premises : forall target component plan recipe,
  tq_pipeline_plan target component=Some (plan,recipe) ->
  let session:=pipeline_session _ component in let original:=source_api_native_origin target session in
  exists sites function,
  tq_native_plan_of (Some original) (tc_pipeline_bits target)
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan /\
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session)
    (stage_source _ _ _ _ _ (pipeline_handle _ component))=Some sites /\
  tq_check_recipe function=Some recipe.
Proof.
  intros target component plan recipe Planned session original;unfold tq_pipeline_plan in Planned.
  destruct (contract_native_bound_plan _ _ _ _) as [sites|] eqn:Sites;[|discriminate].
  destruct (normalized_single_function _) as [function|];[|discriminate].
  destruct (tq_native_plan_of _ _ _ _ _) as [found|] eqn:Selected;[|discriminate].
  destruct (tq_check_recipe function) as [checked|] eqn:Recipe;[|discriminate].
  injection Planned as <- <-.
  exists sites,function;split;[first [exact Selected|reflexivity]|split;[first [exact Sites|reflexivity]|first [exact Recipe|reflexivity]]].
Qed.

(** The published word of an output is the logged word. *)
Lemma tq_outputs_related_chain : forall s cfg context memory xview wview rows state,
  tq_outputs_related s cfg context memory xview wview rows state ->
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  forall idx,(idx<rows*tq_out_plane s)%nat ->
    let r:=(idx/tq_out_plane s)%nat in let b:=(r/tq_out_channels s)%nat in let oc:=(r mod tq_out_channels s)%nat in
    let j:=(idx mod tq_out_plane s)%nat in
    tc_output_related (tq_output_budget s w x b oc j) (tq_source_chain s w x b oc j) (tg_published_word state idx).
Proof.
  intros s cfg context memory xview wview rows state Related w x idx Idx r b oc j.
  destruct (Related idx Idx) as [v [Log Within]].
  unfold tg_published_word;rewrite Log;exact Within.
Qed.
Lemma tq_outputs_related_chain_at : forall params s cfg context memory xview wview rows state,
  tq_outputs_related_at params s cfg context memory xview wview rows state ->
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  forall idx,(idx<rows*tq_out_plane s)%nat ->
    let r:=(idx/tq_out_plane s)%nat in let b:=(r/tq_out_channels s)%nat in let oc:=(r mod tq_out_channels s)%nat in
    let j:=(idx mod tq_out_plane s)%nat in
    tc_output_related (tq_output_budget_at params s w x b oc j) (tq_source_chain s w x b oc j) (tg_published_word state idx).
Proof.
  intros params s cfg context memory xview wview rows state Related w x idx Idx r b oc j.
  destruct (Related idx Idx) as [v [Log Within]].
  unfold tg_published_word;rewrite Log;exact Within.
Qed.

Theorem tq_mixed_stage_sound_at : forall params,tc_profile_admissible params -> forall native target component plan recipe,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  tq_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_sound target (tq_mixed_stage_at params native target component plan recipe).
Proof.
  intros params Admissible native target component plan recipe Conforming Responds Planned values entries result Caller Cond Result.
  destruct (tq_pipeline_plan_premises _ _ _ _ Planned) as [sites [function [Selected [Sites Recipe]]]].
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct (source_api_tf32_phase_conv_refinement_views_at params Admissible target (pipeline_session _ component) _ sites _ function plan values entries
    native Conforming Responds Selected Sites Input recipe Recipe)
    as [rows [output_view [xview [wview [allocation [final [RowsAt [XAt [WAt [OAt [Execute [Present [Final RefMachine]]]]]]]]]]]]].
  cbv zeta in RefMachine;destruct RefMachine as [_ Maximal].
cbn [tq_mixed_stage_at mixed_stage_result] in Result.
  destruct Result as [rows' [output_view' [xview' [wview' [allocation' [actions [state [Views [Present' [Run [Maximal' Equal]]]]]]]]]]].
  destruct (tq_stage_views_unique _ _ _ _ _ _ _ _ _ _ (conj RowsAt (conj XAt (conj WAt OAt))) Views) as [-> [-> [-> ->]]].
  rewrite Present in Present';injection Present' as <-.
  destruct (pipeline_component_source_execution _ _ _ _ _ Caller Execute) as [source [Outcome Source]].
  exists source;split;[exact Outcome|split].
  - exists rows,output_view,xview,wview,allocation,(tg_published_word state).
    split;[exact (conj RowsAt (conj XAt (conj WAt OAt)))|split;[exact Present|split;[|split;[exact Equal|]]]].
    + eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact Source|].
      eapply byte_memory_equiv_trans;[apply caller_result_equiv;exact Final|].
      apply tc_stage_memory_caller_result;exact Present.
    + destruct (Maximal actions state Run Maximal') as [_ Related].
      exact (tq_outputs_related_chain_at params _ _ _ _ _ _ _ _ Related).
  - eapply memory_initialized_extension_trans;[apply tc_stage_memory_extension;[exact Present|intros;apply encode_integer_valid]|].
    apply initialized_extension_equiv,byte_memory_equiv_sym;exact Equal.
Qed.
Theorem tq_mixed_stage_sound : forall native target component plan recipe,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  tq_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_sound target (tq_mixed_stage native target component plan recipe).
Proof. exact (tq_mixed_stage_sound_at _ a100_tc_profile_admissible). Qed.
Theorem tq_mixed_stage_progress_at : forall params,tc_profile_admissible params -> forall native target component plan recipe,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  tq_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_progress target (tq_mixed_stage_at params native target component plan recipe).
Proof.
  intros params Admissible native target component plan recipe Conforming Responds Planned values entries Caller Cond.
  destruct (tq_pipeline_plan_premises _ _ _ _ Planned) as [sites [function [Selected [Sites Recipe]]]].
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct (source_api_tf32_phase_conv_refinement_views_at params Admissible target (pipeline_session _ component) _ sites _ function plan values entries
    native Conforming Responds Selected Sites Input recipe Recipe)
    as [rows [output_view [xview [wview [allocation [final [RowsAt [XAt [WAt [OAt [_ [Present [_ RefMachine]]]]]]]]]]]]].
  cbv zeta in RefMachine;destruct RefMachine as [Exists _].
  destruct Exists as [actions [state [Run Finished]]].
  destruct (tq_native_plan_requires_recipe _ _ _ _ _ _ Selected)
    as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [gridz [_ [_ [_ [_ [_ [GridPositive [GridIs _]]]]]]]]]]]]]]]]]].
  eexists;exists rows,output_view,xview,wview,allocation,actions,state.
  split;[exact (conj RowsAt (conj XAt (conj WAt OAt)))|split;[exact Present|split;[exact Run|split]]].
  - apply tq_finished_maximal;[rewrite GridIs;lia|exact Finished].
  - apply byte_memory_equiv_refl.
Qed.
Theorem tq_mixed_stage_progress : forall native target component plan recipe,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  tq_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_progress target (tq_mixed_stage native target component plan recipe).
Proof. exact (tq_mixed_stage_progress_at _ a100_tc_profile_admissible). Qed.

(** ** The phase convolution with a general scalar epilogue (contraction.tf32_phase_epilogue).
    Its declared semantics ([tqe_mixed_stage]):
    - Result: a maximal run of the phase machine on the stage caller, publishing at each of the first
      [rows*OP] outputs the source's epilogue applied to the machine's word of that output.
    - Relation ([tqe_stage_relation]): there are words [published], each the source chain of its output
      or within [tq_output_budget] of it, such that the source writes the epilogue of the source chain and
      the result writes the epilogue of [published], at every output; nothing else changed. *)
Definition tqe_stage_result native target (plan:tqe_print_plan) (recipe:tqe_recipe) values entries result : Prop :=
  let s:=tqp_shape (tqep_phase plan) in let g:=tqp_geometry (tqep_phase plan) in let grid:=tqp_grid (tqep_phase plan) in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  let word:=tqe_recipe_word cfg context memory values s recipe in
  exists rows output_view xview wview allocation actions state,
  tq_stage_views (tqer_phase recipe) values rows output_view xview wview /\
  memory (view_allocation output_view)=Some allocation /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  tq_run native s g rows grid w x actions tg_initial state /\
  (forall action next,~tq_step native s g rows grid w x action state next) /\
  byte_memory_equiv result (tc_stage_memory memory output_view allocation (rows*tq_out_plane s)
    (fun idx=>encode_integer (config_byte_order cfg) Store32 (word idx (tg_published_word state idx)))).
Definition tqe_stage_relation target (plan:tqe_print_plan) (recipe:tqe_recipe) values entries source result : Prop :=
  let s:=tqp_shape (tqep_phase plan) in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  let word:=tqe_recipe_word cfg context memory values s recipe in
  exists rows output_view xview wview allocation (published:nat->Z),
  tq_stage_views (tqer_phase recipe) values rows output_view xview wview /\
  memory (view_allocation output_view)=Some allocation /\
  byte_memory_equiv source (tc_stage_memory memory output_view allocation (rows*tq_out_plane s)
    (fun idx=>encode_integer (config_byte_order cfg) Store32 (word idx (tq_value_word s cfg context memory xview wview idx)))) /\
  byte_memory_equiv result (tc_stage_memory memory output_view allocation (rows*tq_out_plane s)
    (fun idx=>encode_integer (config_byte_order cfg) Store32 (word idx (published idx)))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  forall idx,(idx<rows*tq_out_plane s)%nat ->
    let r:=(idx/tq_out_plane s)%nat in let b:=(r/tq_out_channels s)%nat in let oc:=(r mod tq_out_channels s)%nat in
    let j:=(idx mod tq_out_plane s)%nat in
    tc_output_related (tq_output_budget s w x b oc j) (tq_source_chain s w x b oc j) (published idx).

Definition tqe_mixed_stage native target (component:source_pipeline_component target) plan recipe : mixed_pipeline_stage target :=
  {|mixed_stage_component:=component;mixed_stage_result:=tqe_stage_result native target plan recipe;
    mixed_stage_relation:=tqe_stage_relation target plan recipe;
    mixed_stage_condition:=fun _ _=>True|}.

(** The relation at a TF32 m16n8k8 profile: [tqe_stage_relation] over [tq_output_budget_at params]; the A100
    relation is its A100 instance (#577). *)
Definition tqe_stage_relation_at params target (plan:tqe_print_plan) (recipe:tqe_recipe) values entries source result : Prop :=
  let s:=tqp_shape (tqep_phase plan) in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  let word:=tqe_recipe_word cfg context memory values s recipe in
  exists rows output_view xview wview allocation (published:nat->Z),
  tq_stage_views (tqer_phase recipe) values rows output_view xview wview /\
  memory (view_allocation output_view)=Some allocation /\
  byte_memory_equiv source (tc_stage_memory memory output_view allocation (rows*tq_out_plane s)
    (fun idx=>encode_integer (config_byte_order cfg) Store32 (word idx (tq_value_word s cfg context memory xview wview idx)))) /\
  byte_memory_equiv result (tc_stage_memory memory output_view allocation (rows*tq_out_plane s)
    (fun idx=>encode_integer (config_byte_order cfg) Store32 (word idx (published idx)))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  forall idx,(idx<rows*tq_out_plane s)%nat ->
    let r:=(idx/tq_out_plane s)%nat in let b:=(r/tq_out_channels s)%nat in let oc:=(r mod tq_out_channels s)%nat in
    let j:=(idx mod tq_out_plane s)%nat in
    tc_output_related (tq_output_budget_at params s w x b oc j) (tq_source_chain s w x b oc j) (published idx).
Definition tqe_mixed_stage_at params native target (component:source_pipeline_component target) plan recipe :
    mixed_pipeline_stage target :=
  {|mixed_stage_component:=component;mixed_stage_result:=tqe_stage_result native target plan recipe;
    mixed_stage_relation:=tqe_stage_relation_at params target plan recipe;
    mixed_stage_condition:=fun _ _=>True|}.

Lemma tqe_pipeline_plan_premises : forall target component plan recipe,
  tqe_pipeline_plan target component=Some (plan,recipe) ->
  let session:=pipeline_session _ component in let original:=source_api_native_origin target session in
  exists sites function,
  tqe_native_plan_of (Some original) (tc_pipeline_bits target)
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan /\
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session)
    (stage_source _ _ _ _ _ (pipeline_handle _ component))=Some sites /\
  tqe_check_recipe function=Some recipe.
Proof.
  intros target component plan recipe Planned session original;unfold tqe_pipeline_plan in Planned.
  destruct (contract_native_bound_plan _ _ _ _) as [sites|] eqn:Sites;[|discriminate].
  destruct (normalized_single_function _) as [function|];[|discriminate].
  destruct (tqe_native_plan_of _ _ _ _ _) as [found|] eqn:Selected;[|discriminate].
  destruct (tqe_check_recipe function) as [checked|] eqn:Recipe;[|discriminate].
  injection Planned as <- <-.
  exists sites,function;split;[first [exact Selected|reflexivity]|split;[first [exact Sites|reflexivity]|first [exact Recipe|reflexivity]]].
Qed.

Theorem tqe_mixed_stage_sound_at : forall params,tc_profile_admissible params -> forall native target component plan recipe,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  tqe_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_sound target (tqe_mixed_stage_at params native target component plan recipe).
Proof.
  intros params Admissible native target component plan recipe Conforming Responds Planned values entries result Caller Cond Result.
  destruct (tqe_pipeline_plan_premises _ _ _ _ Planned) as [sites [function [Selected [Sites Recipe]]]].
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct (source_api_tf32_phase_epilogue_refinement_views_at params Admissible target (pipeline_session _ component) _ sites _ function plan values entries
    native Conforming Responds Selected Sites Input recipe Recipe)
    as [rows [output_view [xview [wview [allocation [final [RowsAt [XAt [WAt [OAt [Execute [Present [Final RefMachine]]]]]]]]]]]]].
  cbv zeta in RefMachine;destruct RefMachine as [_ Maximal].
cbn [tqe_mixed_stage_at mixed_stage_result] in Result.
  destruct Result as [rows' [output_view' [xview' [wview' [allocation' [actions [state [Views [Present' [Run [Maximal' Equal]]]]]]]]]]].
  destruct (tq_stage_views_unique _ _ _ _ _ _ _ _ _ _ (conj RowsAt (conj XAt (conj WAt OAt))) Views) as [-> [-> [-> ->]]].
  rewrite Present in Present';injection Present' as <-.
  destruct (pipeline_component_source_execution _ _ _ _ _ Caller Execute) as [source [Outcome Source]].
  exists source;split;[exact Outcome|split].
  - exists rows,output_view,xview,wview,allocation,(tg_published_word state).
    split;[exact (conj RowsAt (conj XAt (conj WAt OAt)))|split;[exact Present|split;[|split;[exact Equal|]]]].
    + eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact Source|].
      eapply byte_memory_equiv_trans;[apply caller_result_equiv;exact Final|].
      apply tc_stage_memory_caller_result;exact Present.
    + destruct (Maximal actions state Run Maximal') as [_ Related].
      exact (tq_outputs_related_chain_at params _ _ _ _ _ _ _ _ Related).
  - eapply memory_initialized_extension_trans;[apply tc_stage_memory_extension;[exact Present|intros;apply encode_integer_valid]|].
    apply initialized_extension_equiv,byte_memory_equiv_sym;exact Equal.
Qed.
Theorem tqe_mixed_stage_sound : forall native target component plan recipe,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  tqe_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_sound target (tqe_mixed_stage native target component plan recipe).
Proof. exact (tqe_mixed_stage_sound_at _ a100_tc_profile_admissible). Qed.
Theorem tqe_mixed_stage_progress_at : forall params,tc_profile_admissible params -> forall native target component plan recipe,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  tqe_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_progress target (tqe_mixed_stage_at params native target component plan recipe).
Proof.
  intros params Admissible native target component plan recipe Conforming Responds Planned values entries Caller Cond.
  destruct (tqe_pipeline_plan_premises _ _ _ _ Planned) as [sites [function [Selected [Sites Recipe]]]].
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct (source_api_tf32_phase_epilogue_refinement_views_at params Admissible target (pipeline_session _ component) _ sites _ function plan values entries
    native Conforming Responds Selected Sites Input recipe Recipe)
    as [rows [output_view [xview [wview [allocation [final [RowsAt [XAt [WAt [OAt [_ [Present [_ RefMachine]]]]]]]]]]]]].
  cbv zeta in RefMachine;destruct RefMachine as [Exists _].
  destruct Exists as [actions [state [Run Finished]]].
  destruct (tqe_native_plan_requires_recipe _ _ _ _ _ _ Selected)
    as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [gridz [_ [_ [_ [_ [_ [_ [GridPositive [GridIs _]]]]]]]]]]]]]]]]]]]]]]]]].
  eexists;exists rows,output_view,xview,wview,allocation,actions,state.
  split;[exact (conj RowsAt (conj XAt (conj WAt OAt)))|split;[exact Present|split;[exact Run|split]]].
  - apply tq_finished_maximal;[rewrite GridIs;lia|exact Finished].
  - apply byte_memory_equiv_refl.
Qed.
Theorem tqe_mixed_stage_progress : forall native target component plan recipe,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  tqe_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_progress target (tqe_mixed_stage native target component plan recipe).
Proof. exact (tqe_mixed_stage_progress_at _ a100_tc_profile_admissible). Qed.

(** ** Three-component direct windows under value premises. *)
Definition t3_stage_result native target premises (plan:tg_print_plan) recipe values entries result : Prop :=
 let s:=tgp_shape plan in let g:=tgp_geometry plan in let grid:=tgp_grid plan in
 let cfg:=source_contract_memory target in let context:=source_subgroup_context target in let memory:=listed_memory entries in
 exists rows output_view xview wview allocation actions state,
 tg_stage_views recipe values rows output_view xview wview /\ memory (view_allocation output_view)=Some allocation /\
 (tr_premises_hold target premises values entries ->
   t3_run native s g rows grid (tc_view_words cfg context memory wview) (tc_view_words cfg context memory xview)
     actions tg_initial state /\
   (forall action next,~t3_step native s g rows grid (tc_view_words cfg context memory wview)
     (tc_view_words cfg context memory xview) action state next)) /\
 byte_memory_equiv result (tc_stage_memory memory output_view allocation (rows*tg_out_plane s)
   (fun idx=>encode_integer (config_byte_order cfg) Store32 (t3_published_word state idx))).
Definition t3_stage_outputs s g w x rows published := forall idx,(idx<rows*tg_out_plane s)%nat ->
 exists tile m n,tile=tg_out_tile s g idx /\ (m<64)%nat /\ (n<tg_slots g)%nat /\
 tg_slot_activeb s g tile n=true /\ (tg_slot_position s g tile n<tg_out_plane s)%nat /\
 idx=tg_output_index s (tg_tile_batch s g tile*tg_out_channels s+m) (tg_slot_position s g tile n) /\
 t3_native_related s g w x tile m n (published idx) /\
 tc_output_related (t3_source_output_budget s g w x tile m n)
   (tg_source_chain s w x (tg_tile_batch s g tile) m (tg_slot_position s g tile n)) (published idx).
(** The outputs at a TF32 m16n8k8 profile; [t3_stage_outputs] is their A100 instance (#577). *)
Definition t3_stage_outputs_at params s g w x rows published := forall idx,(idx<rows*tg_out_plane s)%nat ->
 exists tile m n,tile=tg_out_tile s g idx /\ (m<64)%nat /\ (n<tg_slots g)%nat /\
 tg_slot_activeb s g tile n=true /\ (tg_slot_position s g tile n<tg_out_plane s)%nat /\
 idx=tg_output_index s (tg_tile_batch s g tile*tg_out_channels s+m) (tg_slot_position s g tile n) /\
 t3_native_related_at params s g w x tile m n (published idx) /\
 tc_output_related (t3_source_output_budget_at params s g w x tile m n)
   (tg_source_chain s w x (tg_tile_batch s g tile) m (tg_slot_position s g tile n)) (published idx).
Definition t3_stage_relation target premises (plan:tg_print_plan) recipe values entries source result : Prop :=
 tr_premises_hold target premises values entries ->
 let s:=tgp_shape plan in let g:=tgp_geometry plan in
 let cfg:=source_contract_memory target in let context:=source_subgroup_context target in let memory:=listed_memory entries in
 exists rows output_view xview wview allocation (published:nat->Z),
 tg_stage_views recipe values rows output_view xview wview /\ memory (view_allocation output_view)=Some allocation /\
 byte_memory_equiv source (tc_stage_memory memory output_view allocation (rows*tg_out_plane s)
   (tg_value_payload s cfg context memory xview wview xview)) /\
 byte_memory_equiv result (tc_stage_memory memory output_view allocation (rows*tg_out_plane s)
   (fun idx=>encode_integer (config_byte_order cfg) Store32 (published idx))) /\
 t3_stage_outputs s g (tc_view_words cfg context memory wview) (tc_view_words cfg context memory xview) rows published.
Definition t3_mixed_stage native target (component:source_pipeline_component target) premises plan recipe : mixed_pipeline_stage target :=
 {|mixed_stage_component:=component;mixed_stage_result:=t3_stage_result native target premises plan recipe;
   mixed_stage_relation:=t3_stage_relation target premises plan recipe;
    mixed_stage_condition:=mma_words_split_at target [tgr_input_position recipe;tgr_weight_position recipe]|}.
Definition t3_stage_relation_at params target premises (plan:tg_print_plan) recipe values entries source result : Prop :=
 tr_premises_hold target premises values entries ->
 let s:=tgp_shape plan in let g:=tgp_geometry plan in
 let cfg:=source_contract_memory target in let context:=source_subgroup_context target in let memory:=listed_memory entries in
 exists rows output_view xview wview allocation (published:nat->Z),
 tg_stage_views recipe values rows output_view xview wview /\ memory (view_allocation output_view)=Some allocation /\
 byte_memory_equiv source (tc_stage_memory memory output_view allocation (rows*tg_out_plane s)
   (tg_value_payload s cfg context memory xview wview xview)) /\
 byte_memory_equiv result (tc_stage_memory memory output_view allocation (rows*tg_out_plane s)
   (fun idx=>encode_integer (config_byte_order cfg) Store32 (published idx))) /\
 t3_stage_outputs_at params s g (tc_view_words cfg context memory wview) (tc_view_words cfg context memory xview) rows published.
Definition t3_mixed_stage_at params native target (component:source_pipeline_component target) premises plan recipe :
   mixed_pipeline_stage target :=
 {|mixed_stage_component:=component;mixed_stage_result:=t3_stage_result native target premises plan recipe;
   mixed_stage_relation:=t3_stage_relation_at params target premises plan recipe;
    mixed_stage_condition:=mma_words_split_at target [tgr_input_position recipe;tgr_weight_position recipe]|}.

Lemma t3_pipeline_plan_base : forall target component premises plan recipe,
 t3_pipeline_plan target component premises=Some (plan,recipe) ->
 exists sites function base slots,
 tg_native_plan_of (Some (source_api_native_origin target (pipeline_session _ component))) (tc_pipeline_bits target)
  (native_noalias_mask (map snd (subgroup_origin_parameters (source_api_native_origin target (pipeline_session _ component))))
    (session_schema _ (pipeline_session _ component))) sites function=Some base /\
 contract_native_bound_plan Index64
  (subgroup_origin_parameters (source_api_native_origin target (pipeline_session _ component)))
  (session_schema _ (pipeline_session _ component)) (stage_source _ _ _ _ _ (pipeline_handle _ component))=Some sites /\
 tg_check_recipe function=Some recipe /\ tg_premises_dischargeb premises function=true /\
 plan=t3_with_geometry base slots /\ tg_shape_validb (tgp_shape plan)=true /\
 t3_classb (tgp_shape plan)=true /\ t3_geometryb (tgp_geometry plan)=true /\
 (0<tgp_grid plan)%nat /\ tg_geometry_validb (tgp_shape plan) (tgp_geometry plan)=true.
Proof.
 intros target component premises plan recipe Planned.
 destruct (t3_pipeline_plan_premises _ _ _ _ _ Planned) as [sites [function [Selected [Sites Recipe]]]].
 destruct (t3_native_plan_premises _ _ _ _ _ _ _ Selected)
   as [Premises [original [slots [base [Origin [Slots [Base [Plan [Shape [Class [Geometry [Grid Fits]]]]]]]]]]]].
 injection Origin as <-.
 unfold tg_geometry_fitsb in Fits;apply Bool.andb_true_iff in Fits as [_ Fits].
 apply Nat.ltb_lt in Grid.
 exists sites,function,base,slots;repeat split;assumption.
Qed.

Lemma t3_stage_words_small : forall target component premises plan recipe values entries xview wview,
 t3_pipeline_plan target component premises=Some (plan,recipe) -> tr_premises_hold target premises values entries ->
 argument_view values (tgr_input_position recipe)=Some xview -> argument_view values (tgr_weight_position recipe)=Some wview ->
 let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
 tc_words_small (tc_view_words cfg context (listed_memory entries) xview) /\
 tc_words_small (tc_view_words cfg context (listed_memory entries) wview).
Proof.
 intros target component premises plan recipe values entries xview wview Planned Premises XAt WAt cfg context.
 destruct (t3_pipeline_plan_base _ _ _ _ _ Planned) as [sites [function [base [slots [Selected [_ [Recipe [Discharge _]]]]]]]].
 destruct (tg_native_plan_requires_recipe _ _ _ _ _ _ Selected)
   as [actual [found [Origin [_ [_ [Matches _]]]]]].
 injection Origin as <-;unfold tg_origin_matchesb in Matches.
 assert (Index:source_contract_index target=Index64).
 { destruct (subgroup_origin_index (source_api_native_origin target (pipeline_session _ component))) eqn:Index;
   [discriminate|exact Index]. }
 unfold tg_premises_dischargeb in Discharge;rewrite Recipe in Discharge.
 apply Bool.andb_true_iff in Discharge as [InputCovered WeightCovered].
 unfold tr_premises_hold in Premises;rewrite Index in Premises.
 split;[exact (tg_premise_words_small _ _ _ _ _ _ _ Premises InputCovered XAt)|
   exact (tg_premise_words_small _ _ _ _ _ _ _ Premises WeightCovered WAt)].
Qed.

Theorem t3_mixed_stage_sound_at : forall params,tc_profile_admissible params -> sg_profile_admissible params ->
 forall native target component premises plan recipe,
 mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
 t3_pipeline_plan target component premises=Some (plan,recipe) -> tg_bias (tgr_shape recipe)=false ->
 mixed_stage_sound target (t3_mixed_stage_at params native target component premises plan recipe).
Proof.
 intros params TcAdmissible SgAdmissible native target component premises plan recipe Conforming Responds Planned NoBias values entries result Caller Cond Result.
 destruct (t3_pipeline_plan_base _ _ _ _ _ Planned)
   as [sites [function [base [slots [Selected [Sites [Recipe [Discharge [Plan [Shape [Class [Three [Grid Geometry]]]]]]]]]]]]].
 pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
 destruct (source_api_tf32_conv_refinement_views_at params TcAdmissible target (pipeline_session _ component) _ sites _ function base values entries native
   Conforming Responds Selected Sites Input recipe Recipe NoBias)
   as [rows [output_view [xview [wview [allocation [final [RowsAt [XAt [WAt [OAt [Execute [Present [Final _]]]]]]]]]]]]].
 cbn [t3_mixed_stage_at mixed_stage_result] in Result.
 destruct Result as [rows' [output_view' [xview' [wview' [allocation' [actions [state [Views [Present' [Native Equal]]]]]]]]]].
 destruct (tg_stage_views_unique _ _ _ _ _ _ _ _ _ _ (conj RowsAt (conj XAt (conj WAt OAt))) Views) as [-> [-> [-> ->]]].
 rewrite Present in Present';injection Present' as <-.
 destruct (pipeline_component_source_execution _ _ _ _ _ Caller Execute) as [source [Outcome Source]].
 exists source;split;[exact Outcome|split].
 - intros Premises.
   destruct (t3_stage_words_small _ _ _ _ _ _ _ _ _ Planned Premises XAt WAt) as [X W].
   destruct (Native Premises) as [Run Stuck].
   destruct (mma_words_split_two _ _ _ _ _ _ _ Cond XAt WAt) as [XSplit WSplit].
   exists rows,output_view,xview,wview,allocation,(t3_published_word state).
   split;[exact (conj RowsAt (conj XAt (conj WAt OAt)))|split;[exact Present|split;[|split;[exact Equal|]]]].
   + subst plan;cbn.
     eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact Source|].
     eapply byte_memory_equiv_trans;[apply caller_result_equiv;exact Final|].
     apply tc_stage_memory_caller_result;exact Present.
   + assert (Valid:forall view,tc_words_valid (tc_view_words (source_contract_memory target) (source_subgroup_context target)
       (listed_memory entries) view)) by (intros view i;apply tc_load_word_valid).
     unfold t3_stage_outputs_at;refine (t3_maximal_outputs_at params SgAdmissible native _ _ _ _ _ _ actions state Conforming Responds Shape Geometry Grid Class Three
       (Valid wview) (Valid xview) W X WSplit XSplit _ Run Stuck).
     exact (t3_class_terms _ Class).
 - eapply memory_initialized_extension_trans;[apply tc_stage_memory_extension;[exact Present|intros;apply encode_integer_valid]|].
   apply initialized_extension_equiv,byte_memory_equiv_sym;exact Equal.
Qed.

Theorem t3_mixed_stage_sound : forall native target component premises plan recipe,
 a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
 t3_pipeline_plan target component premises=Some (plan,recipe) -> tg_bias (tgr_shape recipe)=false ->
 mixed_stage_sound target (t3_mixed_stage native target component premises plan recipe).
Proof. exact (t3_mixed_stage_sound_at _ a100_tc_profile_admissible a100_sg_profile_admissible). Qed.

Theorem t3_mixed_stage_progress_at : forall params,tc_profile_admissible params -> sg_profile_admissible params ->
 forall native target component premises plan recipe,
 mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
 t3_pipeline_plan target component premises=Some (plan,recipe) -> tg_bias (tgr_shape recipe)=false ->
 mixed_stage_progress target (t3_mixed_stage_at params native target component premises plan recipe).
Proof.
 intros params TcAdmissible SgAdmissible native target component premises plan recipe Conforming Responds Planned NoBias values entries Caller Cond.
 destruct (t3_pipeline_plan_base _ _ _ _ _ Planned)
   as [sites [function [base [slots [Selected [Sites [Recipe [Discharge [Plan [Shape [Class [Three [Grid Geometry]]]]]]]]]]]]].
 pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
 destruct (source_api_tf32_conv_refinement_views_at params TcAdmissible target (pipeline_session _ component) _ sites _ function base values entries native
   Conforming Responds Selected Sites Input recipe Recipe NoBias)
   as [rows [output_view [xview [wview [allocation [final [RowsAt [XAt [WAt [OAt [_ [Present _]]]]]]]]]]]].
 destruct (classic (tr_premises_hold target premises values entries)) as [Premises|Outside].
 - destruct (t3_stage_words_small _ _ _ _ _ _ _ _ _ Planned Premises XAt WAt) as [X W].
   destruct (mma_words_split_two _ _ _ _ _ _ _ Cond XAt WAt) as [XSplit WSplit].
   assert (Valid:forall view,tc_words_valid (tc_view_words (source_contract_memory target) (source_subgroup_context target)
     (listed_memory entries) view)) by (intros view i;apply tc_load_word_valid).
   assert (Limit:(tg_terms (tgp_shape plan)<=sg_kact_limit)%nat) by exact (t3_class_terms _ Class).
   destruct (t3_finished_run_exists_at params SgAdmissible native _ _ rows _ _ _ Shape Geometry Grid Three
     (Valid wview) (Valid xview) W X WSplit XSplit Limit Conforming Responds) as [actions [state [Run Finished]]].
   eexists;exists rows,output_view,xview,wview,allocation,actions,state.
   split;[exact (conj RowsAt (conj XAt (conj WAt OAt)))|split;[exact Present|split]].
   + intros _;split;[exact Run|exact (t3_finished_maximal native _ _ _ _ _ _ state Grid Finished)].
   + apply byte_memory_equiv_refl.
 - eexists;exists rows,output_view,xview,wview,allocation,[],tg_initial.
   split;[exact (conj RowsAt (conj XAt (conj WAt OAt)))|split;[exact Present|split]].
   + intros Premises;contradiction.
   + apply byte_memory_equiv_refl.
Qed.
Theorem t3_mixed_stage_progress : forall native target component premises plan recipe,
 a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
 t3_pipeline_plan target component premises=Some (plan,recipe) -> tg_bias (tgr_shape recipe)=false ->
 mixed_stage_progress target (t3_mixed_stage native target component premises plan recipe).
Proof. exact (t3_mixed_stage_progress_at _ a100_tc_profile_admissible a100_sg_profile_admissible). Qed.

(** ** The pre-split TF32 [wgmma] GEMM stage (#798, part C).
    [source_api_presplit_tf32_wgmma_refinement_views_at] is
    [WgmmaPresplitNativeRefinement.source_api_presplit_tf32_wgmma_refinement_at] with the caller views fixed at the
    recipe's positions: the active rows and terms, the two workspace views W_A and W_B and the output view.

    [wp_stage_result] applies the publication log of an exhausted pre-split
    machine run to the caller's output view. [wp_stage_relation] requires
    that same log to cover every active row and column. Its words satisfy
    [WgmmaPresplitNumerics.wps_brun_related] against the declared [gps_bchain].
    [wp_mixed_stage_progress] uses [wgmma_tf32_native_responds] to construct
    the run. A batched GEMM (L1 #3) reads the W_B words of each row's batch. *)
Theorem source_api_presplit_tf32_wgmma_refinement_views_at : forall params,wsp_profile_admissible params ->
  forall target (session:source_session target) bits sites source function plan values entries native,
  wgmma_tf32_numerical_conformance params native ->
  let original:=source_api_native_origin target session in
  wp_native_plan_of (Some original) bits
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  forall given,gps_check_recipe function=Some given ->
  let gs:=wpp_shape plan in let grid:=wpp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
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
    given Given gs grid cfg context memory.
  destruct (wp_native_plan_requires_recipe _ _ _ _ _ _ Selected)
    as [actual [recipe [Origin [Bits [Split [Recipe [Matches [Flag
      [block [gridz [a_extent [b_extent [c_extent [rows_upper [count_upper [Dimensions [AExtent [BExtent [CExtent
      [RowsSite [CountSite [ShapeIs [Block [GridPositive [GridIs Gate]]]]]]]]]]]]]]]]]]]]]]]]].
  injection Origin as <-.
  assert (SameRecipe:given=recipe) by congruence;subst given.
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
  assert (AArgument:argument_view values (gpos_a positions)=Some aview).
  { destruct (wf_position_from_sound _ _ _ _ APosition) as [_ [a_type AAt]];rewrite Nat.sub_0_r in AAt.
    destruct (ParameterEnvironment _ _ _ AAt) as [a_binding [AValue AKnown]].
    rewrite Ha in AKnown;injection AKnown as <-;unfold argument_view;rewrite AValue;reflexivity. }
  assert (BArgument:argument_view values (gpos_b positions)=Some bview).
  { destruct (wf_position_from_sound _ _ _ _ BPosition) as [_ [b_type BAt]];rewrite Nat.sub_0_r in BAt.
    destruct (ParameterEnvironment _ _ _ BAt) as [b_binding [BValue BKnown]].
    rewrite Hb in BKnown;injection BKnown as <-;unfold argument_view;rewrite BValue;reflexivity. }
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
    intros index _;unfold gps_source_payload;rewrite SourceWord,Columns;reflexivity.
  - (* the machine *)
    intros Rows.
    assert (Valid:forall view,tc_words_valid (tc_view_words cfg context memory view))
      by (intros view i;apply tc_load_word_valid).
    assert (Pitch:(k<=gps_pitch gs)%nat) by (unfold k;lia).
    exact (wps_caller_machine_at params Admissible native gs grid _ _ n k Conforming
      ltac:(rewrite Columns;exact ColumnsPositive) Pitch PitchLimit (Valid aview) (Valid bview) Rows BatchRows).
Qed.


Definition wp_stage_views (recipe:gps_recipe) values rows kact output_view aview bview :=
  nth_error values (gpos_rows (gpr_positions recipe))=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  nth_error values (gpos_count (gpr_positions recipe))=Some (ScalarBinding (Bits Index (Z.of_nat kact))) /\
  argument_view values (gpos_a (gpr_positions recipe))=Some aview /\
  argument_view values (gpos_b (gpr_positions recipe))=Some bview /\
  argument_view values (gpos_c (gpr_positions recipe))=Some output_view.
(** The output cells with the logged words written, oldest first (the log is latest first). *)
Fixpoint wp_log_cells cfg (log:list (nat*Z)) cells :=
  match log with
  | []=>cells
  | (index,word)::older=>write_bytes (wp_log_cells cfg older cells) (4*Z.of_nat index)
      (encode_integer (config_byte_order cfg) Store32 word) end.
Definition wp_log_memory cfg (memory:byte_memory) output_view allocation log :=
  subgroup_output_memory memory (view_allocation output_view) allocation (wp_log_cells cfg log (allocation_cells allocation)).
(** The source words of the stage: the declared pre-split chain (of the row's batch, L1 #3). *)
Definition wp_source_payload cfg (gs:gps_shape) (A B:nat->Z) kact :=
  fun index=>encode_integer (config_byte_order cfg) Store32 (gps_bchain gs A B kact (index/gps_columns gs) (index mod gps_columns gs)).

From Kcert.Analyses.wgmma Require Import WgmmaFinishedCover WgmmaConvFinishedCover WgmmaResponseRuns WgmmaConvImages WgmmaTileCover.
From Kcert.Numerics.output Require Import WgmmaPrinterFacts WgmmaStoreCover WgmmaConvResponseRuns.
From Kcert.Analyses.wgmma Require Import WgmmaConvTwoTile WgmmaConvSchedule.

Definition wg_stage_covered rows cols (log:list (nat*Z)) :=
  forall r c,(r<rows)%nat -> (c<cols)%nat -> exists raw,In ((r*cols+c)%nat,raw) log.

Lemma wg_stage_covered_index rows cols log :
  wg_stage_covered rows cols log -> forall i,(i<rows*cols)%nat -> exists raw,In (i,raw) log.
Proof.
  intros Cover i I. assert (C:(0<cols)%nat) by nia.
  destruct (Cover (i/cols)%nat (i mod cols)%nat ltac:(apply Nat.div_lt_upper_bound;nia)
    ltac:(apply Nat.mod_upper_bound;lia)) as [raw Written].
  replace (i/cols*cols+i mod cols)%nat with i in Written by (pose proof (Nat.div_mod i cols ltac:(lia));nia).
  exists raw;exact Written.
Qed.

Definition wp_stage_result native target (plan:wp_print_plan) (recipe:gps_recipe) values entries result : Prop :=
  let gs:=wpp_shape plan in let grid:=wpp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows kact output_view aview bview allocation base actions state,
  wp_stage_views recipe values rows kact output_view aview bview /\
  memory (view_allocation output_view)=Some allocation /\
  let A:=tc_view_words cfg context memory aview in let B:=tc_view_words cfg context memory bview in
  let s:=wpl_shape gs rows kact in let pad:=wgg_pad kact in
  ((state=wg_initial /\ actions=[]) \/ (0<rows)%nat /\
    wpm_brun native (wpl_fast kact) s (wpl_plan s grid base) grid (wps_xa gs A pad) (fun row=>wps_xb gs (gps_b_at gs B row) pad)
      actions wg_initial state) /\
  wp_schedule_exhausted s grid state /\
  byte_memory_equiv result (wp_log_memory cfg memory output_view allocation (wg_log state)) /\
  wg_stage_covered rows (gps_columns gs) (wg_log state).

Definition wp_stage_relation params target (plan:wp_print_plan) (recipe:gps_recipe) values entries source result : Prop :=
  let gs:=wpp_shape plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows kact output_view aview bview allocation (log:list (nat*Z)),
  wp_stage_views recipe values rows kact output_view aview bview /\
  memory (view_allocation output_view)=Some allocation /\
  let A:=tc_view_words cfg context memory aview in let B:=tc_view_words cfg context memory bview in
  let s:=wpl_shape gs rows kact in let pad:=wgg_pad kact in
  byte_memory_equiv source (tc_stage_memory memory output_view allocation (rows*gps_columns gs) (wp_source_payload cfg gs A B kact)) /\
  (byte_memory_equiv result (wp_log_memory cfg memory output_view allocation log) /\
   wg_stage_covered rows (gps_columns gs) log) /\
  forall index word,In (index,word) log ->
    exists row col,(row<rows)%nat /\ (col<gps_columns gs)%nat /\ index=(row*gps_columns gs+col)%nat /\
      tc_output_related (wx_output_budget params s pad (wx_norm s (wps_xa gs A pad) (wps_xb gs (gps_b_at gs B row) pad) row col))
        (gps_bchain gs A B kact row col) word.

Definition wp_mixed_stage params native target (component:source_pipeline_component target) plan recipe : mixed_pipeline_stage target :=
  {|mixed_stage_component:=component;mixed_stage_result:=wp_stage_result native target plan recipe;
    mixed_stage_relation:=wp_stage_relation params target plan recipe;
    mixed_stage_condition:=fun _ _=>True|}.

Lemma wp_stage_views_unique : forall recipe values rows kact output_view aview bview rows' kact' output_view' aview' bview',
  wp_stage_views recipe values rows kact output_view aview bview ->
  wp_stage_views recipe values rows' kact' output_view' aview' bview' ->
  rows'=rows /\ kact'=kact /\ output_view'=output_view /\ aview'=aview /\ bview'=bview.
Proof.
  intros recipe values rows kact output_view aview bview rows' kact' output_view' aview' bview'
    [R [K [Av [Bv O]]]] [R' [K' [Av' [Bv' O']]]].
  rewrite R in R';rewrite K in K';rewrite Av in Av';rewrite Bv in Bv';rewrite O in O'.
  injection R' as R';injection K' as K';injection Av' as Av';injection Bv' as Bv';injection O' as O'.
  repeat split;[lia|lia|congruence|congruence|congruence].
Qed.
Lemma wp_log_cells_extension : forall cfg log cells,cells_initialized_extension cells (wp_log_cells cfg log cells).
Proof.
  intros cfg log cells;induction log as [|[index word] older IH];cbn [wp_log_cells].
  - intros address Initialized;exact Initialized.
  - intros address Initialized;apply write_bytes_initialized_extension;[apply encode_integer_valid|apply IH;exact Initialized].
Qed.
Lemma wp_log_memory_extension : forall cfg memory output_view allocation log,
  memory (view_allocation output_view)=Some allocation ->
  memory_initialized_extension memory (wp_log_memory cfg memory output_view allocation log).
Proof.
  intros cfg memory output_view allocation log Present id.
  unfold wp_log_memory,subgroup_output_memory,replace_allocation.
  destruct (Nat.eqb id (view_allocation output_view)) eqn:Same.
  - apply Nat.eqb_eq in Same;subst id;rewrite Present;split;[reflexivity|].
    apply wp_log_cells_extension.
  - destruct (memory id);[split;[reflexivity|intros address Initialized;exact Initialized]|exact I].
Qed.
Lemma wp_pipeline_plan_premises : forall target component plan recipe,
  wp_pipeline_plan target component=Some (plan,recipe) ->
  let session:=pipeline_session _ component in let original:=source_api_native_origin target session in
  exists sites function,
  wp_native_plan_of (Some original) (tc_pipeline_bits target)
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan /\
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session)
    (stage_source _ _ _ _ _ (pipeline_handle _ component))=Some sites /\
  gps_check_recipe function=Some recipe.
Proof.
  intros target component plan recipe Planned session original;unfold wp_pipeline_plan in Planned.
  destruct (wp_pipeline_targetb target);[|discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|] eqn:Sites;[|discriminate].
  destruct (normalized_single_function _) as [function|];[|discriminate].
  destruct (wp_native_plan_of _ _ _ _ _) as [found|] eqn:Selected;[|discriminate].
  destruct (gps_check_recipe function) as [checked|] eqn:Recipe;[|discriminate].
  injection Planned as <- <-.
  exists sites,function;split;[first [exact Selected|reflexivity]|split;[first [exact Sites|reflexivity]|first [exact Recipe|reflexivity]]].
Qed.

Theorem wp_mixed_stage_sound : forall params,wsp_profile_admissible params ->
  forall native target component plan recipe,
  wgmma_tf32_numerical_conformance params native ->
  wp_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_sound target (wp_mixed_stage params native target component plan recipe).
Proof.
  intros params Admissible native target component plan recipe Conforming Planned values entries result Caller Cond Result.
  destruct (wp_pipeline_plan_premises _ _ _ _ Planned) as [sites [function [Selected [Sites Recipe]]]].
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct (source_api_presplit_tf32_wgmma_refinement_views_at params Admissible target (pipeline_session _ component) _ sites _
    function plan values entries native Conforming Selected Sites Input recipe Recipe)
    as [rows [kact [output_view [aview [bview [allocation [final
      [RowsAt [CountAt [AAt [BAt [OAt [Execute [Present [Final Machine]]]]]]]]]]]]]]].
  cbn [wp_mixed_stage mixed_stage_result] in Result.
  destruct Result as [rows' [kact' [output_view' [aview' [bview' [allocation' [base [actions [state
    [Views [Present' [Run [_ [Equal Covered]]]]]]]]]]]]]].
  destruct (wp_stage_views_unique _ _ _ _ _ _ _ _ _ _ _ _ (conj RowsAt (conj CountAt (conj AAt (conj BAt OAt)))) Views)
    as [-> [-> [-> [-> ->]]]].
  rewrite Present in Present';injection Present' as <-.
  destruct (pipeline_component_source_execution _ _ _ _ _ Caller Execute) as [source [Outcome Source]].
  exists source;split;[exact Outcome|split].
  - exists rows,kact,output_view,aview,bview,allocation,(wg_log state).
    split;[exact (conj RowsAt (conj CountAt (conj AAt (conj BAt OAt))))|split;[exact Present|split;[|split;[exact (conj Equal Covered)|]]]].
    + eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact Source|].
      eapply byte_memory_equiv_trans;[apply caller_result_equiv;exact Final|].
      apply tc_stage_memory_caller_result;exact Present.
    + cbv zeta;intros index word Logged.
      destruct Run as [[Initial _]|[Rows Runs]];[subst state;contradiction|].
      destruct (Machine Rows) as [_ [_ [_ Related]]].
      destruct (Related base actions state Runs index word Logged) as [row [col [Row [Col [Index Within]]]]].
      exists row,col;split;[exact Row|split;[exact Col|split;[exact Index|exact Within]]].
  - eapply memory_initialized_extension_trans;[apply wp_log_memory_extension;exact Present|].
    apply initialized_extension_equiv,byte_memory_equiv_sym;exact Equal.
Qed.
(** Progress uses an exhausted schedule and the actual output log. *)
Theorem wp_mixed_stage_progress : forall params,wsp_profile_admissible params ->
  forall native target component plan recipe,
  wgmma_tf32_numerical_conformance params native -> wgmma_tf32_native_responds native ->
  wp_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_progress target (wp_mixed_stage params native target component plan recipe).
Proof.
  intros params Admissible native target component plan recipe Conforming Responds Planned values entries Caller Cond.
  destruct (wp_pipeline_plan_premises _ _ _ _ Planned) as [sites [function [Selected [Sites Recipe]]]].
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct (source_api_presplit_tf32_wgmma_refinement_views_at params Admissible target (pipeline_session _ component) _ sites _
    function plan values entries native Conforming Selected Sites Input recipe Recipe)
    as [rows [kact [output_view [aview [bview [allocation [final
      [RowsAt [CountAt [AAt [BAt [OAt [_ [Present _]]]]]]]]]]]]]].
  set (read:=tc_view_words (source_contract_memory target) (source_subgroup_context target) (listed_memory entries)).
  assert (Valid:forall view,tc_words_valid (read view)) by (intros view i;apply tc_load_word_valid).
  pose proof (wp_selected_grid _ _ _ _ _ _ Selected) as G.
  destruct (wp_caller_complete_run native (wpl_fast kact) (wpp_shape plan) rows kact (wpp_grid plan)
    (read aview) (read bview) Responds G (Valid _) (Valid _)) as [actions [state [Run [Done Complete]]]].
  eexists;exists rows,kact,output_view,aview,bview,allocation,0%Z,actions,state.
  split;[exact (conj RowsAt (conj CountAt (conj AAt (conj BAt OAt))))|split;[exact Present|]].
  split.
  - destruct rows as [|rows'];[left;eapply wp_run_empty_rows;exact Run|right;split;[lia|exact Run]].
  - split;[exact Done|];split;[apply byte_memory_equiv_refl|exact Complete].
Qed.


(** ** The wide single-TF32 [wgmma] GEMM stage (#598).
    [WgmmaWideViewsRefinement.source_api_tf32_wgmma_wide_refinement_views_at] is the single-stage refinement of a
    single-TF32 GEMM stage whose emission selects the wide kernel ([contraction.tf32_wgmma [grid] ["wide"]],
    emit/WgmmaWideGemmPrinter.v, [ww_native_plan_of] with [wwp_split plan = false]), with the caller views fixed at
    the recipe's positions: the active rows and terms, the A and B views and the output view.

    [ww_stage_result] applies the publication log of an exhausted wide machine run to the caller's output view.
    [ww_stage_relation] requires that same log to cover every active row and column; its words satisfy
    [WgmmaWideNumerics.ww_outputs_related] against the declared single-TF32 chain [gt_chain], within
    [wgg_output_budget]. [ww_mixed_stage_progress] uses [wgmma_tf32_native_responds] to construct the run
    ([WgmmaWideRuns.ww_complete_run]). The stage reads A and B directly: no workspace, no pre-pass. *)
Definition ww_stage_views (recipe:gm_recipe) values rows kact output_view aview bview :=
  nth_error values (gpos_rows (gmr_positions recipe))=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  nth_error values (gpos_count (gmr_positions recipe))=Some (ScalarBinding (Bits Index (Z.of_nat kact))) /\
  argument_view values (gpos_a (gmr_positions recipe))=Some aview /\
  argument_view values (gpos_b (gmr_positions recipe))=Some bview /\
  argument_view values (gpos_c (gmr_positions recipe))=Some output_view.
Lemma ww_stage_views_unique : forall recipe values rows kact output_view aview bview rows' kact' output_view' aview' bview',
  ww_stage_views recipe values rows kact output_view aview bview ->
  ww_stage_views recipe values rows' kact' output_view' aview' bview' ->
  rows'=rows /\ kact'=kact /\ output_view'=output_view /\ aview'=aview /\ bview'=bview.
Proof.
  intros recipe values rows kact output_view aview bview rows' kact' output_view' aview' bview'
    [R [K [Av [Bv O]]]] [R' [K' [Av' [Bv' O']]]].
  rewrite R in R';rewrite K in K';rewrite Av in Av';rewrite Bv in Bv';rewrite O in O'.
  injection R' as R';injection K' as K';injection Av' as Av';injection Bv' as Bv';injection O' as O'.
  repeat split;[lia|lia|congruence|congruence|congruence].
Qed.
(** The source words of the stage: the declared single-TF32 chain. *)
Definition ww_source_payload cfg (gs:gt_shape) (A B:nat->Z) kact :=
  fun index=>encode_integer (config_byte_order cfg) Store32 (gt_chain gs A B kact (index/gt_columns gs) (index mod gt_columns gs)).

Definition ww_stage_result native target (plan:ww_print_plan) (recipe:gm_recipe) values entries result : Prop :=
  let gs:=wwp_shape plan in let grid:=wwp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows kact output_view aview bview allocation base actions state,
  ww_stage_views recipe values rows kact output_view aview bview /\
  memory (view_allocation output_view)=Some allocation /\
  let A:=tc_view_words cfg context memory aview in let B:=tc_view_words cfg context memory bview in
  let s:=ww_shape (ww_single_kind (wwp_narrow plan)) gs rows kact in
  ((state=wg_initial /\ actions=[]) \/ (0<rows)%nat /\
    ww_run native s (ww_plan (ww_single_kind (wwp_narrow plan)) s grid base) grid (wgg_a gs A kact) (wgg_b gs B kact) actions wg_initial state) /\
  wp_schedule_exhausted s grid state /\
  byte_memory_equiv result (wp_log_memory cfg memory output_view allocation (wg_log state)) /\
  wg_stage_covered rows (gt_columns gs) (wg_log state).

Definition ww_stage_relation params target (plan:ww_print_plan) (recipe:gm_recipe) values entries source result : Prop :=
  let gs:=wwp_shape plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows kact output_view aview bview allocation (log:list (nat*Z)),
  ww_stage_views recipe values rows kact output_view aview bview /\
  memory (view_allocation output_view)=Some allocation /\
  let A:=tc_view_words cfg context memory aview in let B:=tc_view_words cfg context memory bview in
  byte_memory_equiv source (tc_stage_memory memory output_view allocation (rows*gt_columns gs) (ww_source_payload cfg gs A B kact)) /\
  (byte_memory_equiv result (wp_log_memory cfg memory output_view allocation log) /\
   wg_stage_covered rows (gt_columns gs) log) /\
  forall index word,In (index,word) log ->
    exists row col,(row<rows)%nat /\ (col<gt_columns gs)%nat /\ index=(row*gt_columns gs+col)%nat /\
      tc_output_related (wgg_output_budget params (ww_shape (ww_single_kind (wwp_narrow plan)) gs rows kact) (wgg_a gs A kact) (wgg_b gs B kact) row col)
        (gt_chain gs A B kact row col) word.

Definition ww_mixed_stage params native target (component:source_pipeline_component target) plan recipe : mixed_pipeline_stage target :=
  {|mixed_stage_component:=component;mixed_stage_result:=ww_stage_result native target plan recipe;
    mixed_stage_relation:=ww_stage_relation params target plan recipe;
    mixed_stage_condition:=fun _ _=>True|}.

Lemma ww_pipeline_plan_premises : forall target component plan recipe,
  ww_pipeline_plan target component=Some (plan,recipe) ->
  let session:=pipeline_session _ component in let original:=source_api_native_origin target session in
  exists sites function,
  ww_native_plan_of (Some original) (tc_pipeline_bits target)
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan /\
  wwp_split plan=false /\
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session)
    (stage_source _ _ _ _ _ (pipeline_handle _ component))=Some sites /\
  ww_recipe_of function=Some (false,recipe).
Proof.
  intros target component plan recipe Planned session original;unfold ww_pipeline_plan in Planned.
  destruct (wp_pipeline_targetb target);[|discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|] eqn:Sites;[|discriminate].
  destruct (normalized_single_function _) as [function|];[|discriminate].
  destruct (ww_native_plan_of _ _ _ _ _) as [found|] eqn:Selected;[|discriminate].
  destruct (ww_recipe_of function) as [[split r]|] eqn:Recipe;[|discriminate].
  destruct (split || wwp_split found) eqn:Single;[discriminate|].
  injection Planned as <- <-.
  apply Bool.orb_false_iff in Single as [NoSplit NoPlanSplit].
  subst split.
  exists sites,function;split;[first [exact Selected|reflexivity]|split;[exact NoPlanSplit|split;[first [exact Sites|reflexivity]|first [exact Recipe|reflexivity]]]].
Qed.

Lemma ww_selected_grid origin bits flags sites f plan :
  ww_native_plan_of origin bits flags sites f=Some plan -> 0<wwp_grid plan.
Proof.
  intros P;destruct (ww_native_plan_requires_recipe _ _ _ _ _ _ P)
    as [actual [recipe [Origin [Bits [RecipeOf [Matches [Flag
      [block [gridz [a_extent [b_extent [c_extent [rows_upper [count_upper [Dimensions [AExtent [BExtent [CExtent
      [RowsSite [CountSite [ShapeIs [Block [GridPositive [GridIs [CountLimit [Extents TmaShape]]]]]]]]]]]]]]]]]]]]]]]]]].
  rewrite GridIs;lia.
Qed.

Theorem ww_mixed_stage_sound : forall params,wg_profile_admissible params ->
  forall native target component plan recipe,
  wgmma_tf32_numerical_conformance params native ->
  ww_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_sound target (ww_mixed_stage params native target component plan recipe).
Proof.
  intros params Admissible native target component plan recipe Conforming Planned values entries result Caller Cond Result.
  destruct (ww_pipeline_plan_premises _ _ _ _ Planned) as [sites [function [Selected [Single [Sites Recipe]]]]].
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct (source_api_tf32_wgmma_wide_refinement_views_at params Admissible target (pipeline_session _ component) _ sites _
    function plan values entries native Conforming Selected Single Sites Input recipe Recipe)
    as [rows [kact [output_view [aview [bview [allocation [final
      [RowsAt [CountAt [AAt [BAt [OAt [Execute [Present [Final Machine]]]]]]]]]]]]]]].
  cbn [ww_mixed_stage mixed_stage_result] in Result.
  destruct Result as [rows' [kact' [output_view' [aview' [bview' [allocation' [base [actions [state
    [Views [Present' [Run [_ [Equal Covered]]]]]]]]]]]]]].
  destruct (ww_stage_views_unique _ _ _ _ _ _ _ _ _ _ _ _ (conj RowsAt (conj CountAt (conj AAt (conj BAt OAt)))) Views)
    as [-> [-> [-> [-> ->]]]].
  rewrite Present in Present';injection Present' as <-.
  destruct (pipeline_component_source_execution _ _ _ _ _ Caller Execute) as [source [Outcome Source]].
  exists source;split;[exact Outcome|split].
  - exists rows,kact,output_view,aview,bview,allocation,(wg_log state).
    split;[exact (conj RowsAt (conj CountAt (conj AAt (conj BAt OAt))))|split;[exact Present|split;[|split;[exact (conj Equal Covered)|]]]].
    + eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact Source|].
      eapply byte_memory_equiv_trans;[apply caller_result_equiv;exact Final|].
      apply tc_stage_memory_caller_result;exact Present.
    + cbv zeta;intros index word Logged.
      destruct Run as [[Initial _]|[Rows Runs]];[subst state;contradiction|].
      destruct (Machine Rows) as [_ [_ Related]].
      destruct (Related base actions state Runs index word Logged) as [row [col [Row [Col [Index Within]]]]].
      exists row,col;split;[exact Row|split;[exact Col|split;[exact Index|exact Within]]].
  - eapply memory_initialized_extension_trans;[apply wp_log_memory_extension;exact Present|].
    apply initialized_extension_equiv,byte_memory_equiv_sym;exact Equal.
Qed.
(** Progress uses an exhausted schedule and the actual output log. *)
Theorem ww_mixed_stage_progress : forall params,wg_profile_admissible params ->
  forall native target component plan recipe,
  wgmma_tf32_numerical_conformance params native -> wgmma_tf32_native_responds native ->
  ww_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_progress target (ww_mixed_stage params native target component plan recipe).
Proof.
  intros params Admissible native target component plan recipe Conforming Responds Planned values entries Caller Cond.
  destruct (ww_pipeline_plan_premises _ _ _ _ Planned) as [sites [function [Selected [Single [Sites Recipe]]]]].
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct (source_api_tf32_wgmma_wide_refinement_views_at params Admissible target (pipeline_session _ component) _ sites _
    function plan values entries native Conforming Selected Single Sites Input recipe Recipe)
    as [rows [kact [output_view [aview [bview [allocation [final
      [RowsAt [CountAt [AAt [BAt [OAt [_ [Present _]]]]]]]]]]]]]].
  set (read:=tc_view_words (source_contract_memory target) (source_subgroup_context target) (listed_memory entries)).
  assert (Valid:forall view,tc_words_valid (read view)) by (intros view i;apply tc_load_word_valid).
  pose proof (ww_selected_grid _ _ _ _ _ _ Selected) as G.
  destruct (ww_complete_run native (wwp_narrow plan) (wwp_shape plan) rows kact 0%Z (wwp_grid plan) (read aview) (read bview) Responds G
    ltac:(destruct (wwp_narrow plan);reflexivity) (Valid _) (Valid _)) as [actions [state [Run [Done Complete]]]].
  eexists;exists rows,kact,output_view,aview,bview,allocation,0%Z,actions,state.
  split;[exact (conj RowsAt (conj CountAt (conj AAt (conj BAt OAt))))|split;[exact Present|]].
  split.
  - destruct rows as [|rows'];[left;eapply ww_run_empty_rows;exact Run|right;split;[lia|exact Run]].
  - split;[exact Done|];split;[apply byte_memory_equiv_refl|exact Complete].
Qed.

Theorem ww_mixed_stage_sound_split : forall params,wsp_profile_admissible params ->
  forall native target component plan recipe,
  wgmma_tf32_numerical_conformance params native ->
  ww_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_sound target (ww_mixed_stage params native target component plan recipe).
Proof.
  intros params Admissible;destruct (wc_split_profile_admissible params Admissible) as [Wg Tc].
  exact (ww_mixed_stage_sound params Wg).
Qed.
Theorem ww_mixed_stage_progress_split : forall params,wsp_profile_admissible params ->
  forall native target component plan recipe,
  wgmma_tf32_numerical_conformance params native -> wgmma_tf32_native_responds native ->
  ww_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_progress target (ww_mixed_stage params native target component plan recipe).
Proof.
  intros params Admissible;destruct (wc_split_profile_admissible params Admissible) as [Wg Tc].
  exact (ww_mixed_stage_progress params Wg).
Qed.
Theorem ww_mixed_stage_sound_documented : forall native target component plan recipe,
  h100_wgmma_tf32_documented_conformance native ->
  ww_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_sound target (ww_mixed_stage wgmma_tf32_documented_parameters native target component plan recipe).
Proof. exact (ww_mixed_stage_sound_split _ wgmma_documented_split_admissible). Qed.
Theorem ww_mixed_stage_progress_documented : forall native target component plan recipe,
  h100_wgmma_tf32_documented_conformance native -> h100_wgmma_tf32_native_responds native ->
  ww_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_progress target (ww_mixed_stage wgmma_tf32_documented_parameters native target component plan recipe).
Proof. exact (ww_mixed_stage_progress_split _ wgmma_documented_split_admissible). Qed.

(** ** The in-kernel pre-split TF32 [wgmma] GEMM stage
    [WgmmaPresplitInkernelRefinement.source_api_presplit_inkernel_refinement_views_at] is the single-stage refinement
    of a split-TF32 GEMM stage whose emission selects the in-kernel pre-split kernel (emit/WgmmaPresplitGemmPrinter.v,
    [wpi_native_plan_of]), with the caller views fixed at the recipe's positions.

    [wpi_stage_result] uses the same exhausted machine at the caller's operand
    words split by [presplit_words]. The machine publishes every active row
    and column, including each slice's rows in a split-K partial workspace.
    [wpi_stage_relation] relates those publications to [gt_chain] at the
    [wsg_output_budget] of the separate-pre-pass pipeline. *)
Definition wpi_stage_views (recipe:gm_recipe) values rows kact output_view aview bview :=
  nth_error values (gpos_rows (gmr_positions recipe))=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  nth_error values (gpos_count (gmr_positions recipe))=Some (ScalarBinding (Bits Index (Z.of_nat kact))) /\
  argument_view values (gpos_a (gmr_positions recipe))=Some aview /\
  argument_view values (gpos_b (gmr_positions recipe))=Some bview /\
  argument_view values (gpos_c (gmr_positions recipe))=Some output_view.
Definition wpi_source_payload cfg (gc:gt_shape) (A B:nat->Z) kact :=
  fun index=>encode_integer (config_byte_order cfg) Store32 (gt_chain gc A B kact (index/gt_columns gc) (index mod gt_columns gc)).

Definition wpi_stage_result native target (plan:wpi_print_plan) (recipe:gm_recipe) values entries result : Prop :=
  let gc:=wpip_shape plan in let K:=wpip_count plan in let grid:=wpip_grid plan in
  let gs:=wpi_presplit_shape gc K in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows kact output_view aview bview allocation base actions state,
  wpi_stage_views recipe values rows kact output_view aview bview /\
  memory (view_allocation output_view)=Some allocation /\
  let A:=tc_view_words cfg context memory aview in let B:=tc_view_words cfg context memory bview in
  let s:=wpl_shape gs rows kact in let pad:=wgg_pad kact in
  let fast:=wpi_fast (gt_a_batched (gt_operands gc)) kact rows (gt_rows_cap gc) in
  let WA:=presplit_words PresplitRows (gt_rows_cap gc) K (wpi_flat (wpi_a_view gc A) K) in
  let WB:=presplit_words PresplitRows (gps_batches gs*gt_columns gc) K (wpi_flat (wpi_b_view gc B) K) in
  ((state=wg_initial /\ actions=[]) \/ (0<rows)%nat /\
    wpm_brun native fast s (wpl_plan s grid base) grid (wps_xa gs WA pad) (fun row=>wps_xb gs (gps_b_at gs WB row) pad)
      actions wg_initial state) /\
  wp_schedule_exhausted s grid state /\
  byte_memory_equiv result (wp_log_memory cfg memory output_view allocation (wg_log state)) /\
  wg_stage_covered rows (gt_columns gc) (wg_log state).

Definition wpi_stage_relation params target (plan:wpi_print_plan) (recipe:gm_recipe) values entries source result : Prop :=
  let gc:=wpip_shape plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows kact output_view aview bview allocation (log:list (nat*Z)),
  wpi_stage_views recipe values rows kact output_view aview bview /\
  memory (view_allocation output_view)=Some allocation /\
  let A:=tc_view_words cfg context memory aview in let B:=tc_view_words cfg context memory bview in
  byte_memory_equiv source (tc_stage_memory memory output_view allocation (rows*gt_columns gc) (wpi_source_payload cfg gc A B kact)) /\
  (byte_memory_equiv result (wp_log_memory cfg memory output_view allocation log) /\
   wg_stage_covered rows (gt_columns gc) log) /\
  forall index word,In (index,word) log ->
    exists row col,(row<rows)%nat /\ (col<gt_columns gc)%nat /\ index=(row*gt_columns gc+col)%nat /\
      tc_output_related (wsg_output_budget params gc A B kact row col) (gt_chain gc A B kact row col) word.

Definition wpi_mixed_stage params native target (component:source_pipeline_component target) plan recipe : mixed_pipeline_stage target :=
  {|mixed_stage_component:=component;mixed_stage_result:=wpi_stage_result native target plan recipe;
    mixed_stage_relation:=wpi_stage_relation params target plan recipe;
    mixed_stage_condition:=fun _ _=>True|}.

Lemma wpi_stage_views_unique : forall recipe values rows kact output_view aview bview rows' kact' output_view' aview' bview',
  wpi_stage_views recipe values rows kact output_view aview bview ->
  wpi_stage_views recipe values rows' kact' output_view' aview' bview' ->
  rows'=rows /\ kact'=kact /\ output_view'=output_view /\ aview'=aview /\ bview'=bview.
Proof.
  intros recipe values rows kact output_view aview bview rows' kact' output_view' aview' bview'
    [R [K [Av [Bv O]]]] [R' [K' [Av' [Bv' O']]]].
  rewrite R in R';rewrite K in K';rewrite Av in Av';rewrite Bv in Bv';rewrite O in O'.
  injection R' as R';injection K' as K';injection Av' as Av';injection Bv' as Bv';injection O' as O'.
  repeat split;[lia|lia|congruence|congruence|congruence].
Qed.
Lemma wpi_pipeline_plan_premises : forall target component plan recipe,
  wpi_pipeline_plan target component=Some (plan,recipe) ->
  let session:=pipeline_session _ component in let original:=source_api_native_origin target session in
  exists sites function,
  wpi_native_plan_of (Some original) (tc_pipeline_bits target)
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan /\
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session)
    (stage_source _ _ _ _ _ (pipeline_handle _ component))=Some sites /\
  gm_check_recipe function=Some recipe.
Proof.
  intros target component plan recipe Planned session original;unfold wpi_pipeline_plan in Planned.
  destruct (wp_pipeline_targetb target);[|discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|] eqn:Sites;[|discriminate].
  destruct (normalized_single_function _) as [function|];[|discriminate].
  destruct (wpi_native_plan_of _ _ _ _ _) as [found|] eqn:Selected;[|discriminate].
  destruct (gm_check_recipe function) as [checked|] eqn:Recipe;[|discriminate].
  injection Planned as <- <-.
  exists sites,function;split;[first [exact Selected|reflexivity]|split;[first [exact Sites|reflexivity]|first [exact Recipe|reflexivity]]].
Qed.

Theorem wpi_mixed_stage_sound : forall params,wsp_profile_admissible params ->
  forall native target component plan recipe,
  wgmma_tf32_numerical_conformance params native ->
  wpi_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_sound target (wpi_mixed_stage params native target component plan recipe).
Proof.
  intros params Admissible native target component plan recipe Conforming Planned values entries result Caller Cond Result.
  destruct (wpi_pipeline_plan_premises _ _ _ _ Planned) as [sites [function [Selected [Sites Recipe]]]].
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct (source_api_presplit_inkernel_refinement_views_at params Admissible target (pipeline_session _ component) _ sites _
    function plan values entries native Conforming Selected Sites Input recipe Recipe)
    as [rows [kact [output_view [aview [bview [allocation [final
      [RowsAt [CountAt [AAt [BAt [OAt [Execute [Present [Final Machine]]]]]]]]]]]]]]].
  cbn [wpi_mixed_stage mixed_stage_result] in Result.
  destruct Result as [rows' [kact' [output_view' [aview' [bview' [allocation' [base [actions [state
    [Views [Present' [Run [_ [Equal Covered]]]]]]]]]]]]]].
  destruct (wpi_stage_views_unique _ _ _ _ _ _ _ _ _ _ _ _ (conj RowsAt (conj CountAt (conj AAt (conj BAt OAt)))) Views)
    as [-> [-> [-> [-> ->]]]].
  rewrite Present in Present';injection Present' as <-.
  destruct (pipeline_component_source_execution _ _ _ _ _ Caller Execute) as [source [Outcome Source]].
  exists source;split;[exact Outcome|split].
  - exists rows,kact,output_view,aview,bview,allocation,(wg_log state).
    split;[exact (conj RowsAt (conj CountAt (conj AAt (conj BAt OAt))))|split;[exact Present|split;[|split;[exact (conj Equal Covered)|]]]].
    + eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact Source|].
      eapply byte_memory_equiv_trans;[apply caller_result_equiv;exact Final|].
      apply tc_stage_memory_caller_result;exact Present.
    + cbv zeta;intros index word Logged.
      destruct Run as [[Initial _]|[Rows Runs]];[subst state;contradiction|].
      destruct (Machine Rows) as [_ [_ [_ Related]]].
      exact (Related base actions state Runs index word Logged).
  - eapply memory_initialized_extension_trans;[apply wp_log_memory_extension;exact Present|].
    apply initialized_extension_equiv,byte_memory_equiv_sym;exact Equal.
Qed.
(** Progress uses an exhausted schedule and the actual output log. *)
Theorem wpi_mixed_stage_progress : forall params,wsp_profile_admissible params ->
  forall native target component plan recipe,
  wgmma_tf32_numerical_conformance params native -> wgmma_tf32_native_responds native ->
  wpi_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_progress target (wpi_mixed_stage params native target component plan recipe).
Proof.
  intros params Admissible native target component plan recipe Conforming Responds Planned values entries Caller Cond.
  destruct (wpi_pipeline_plan_premises _ _ _ _ Planned) as [sites [function [Selected [Sites Recipe]]]].
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct (source_api_presplit_inkernel_refinement_views_at params Admissible target (pipeline_session _ component) _ sites _
    function plan values entries native Conforming Selected Sites Input recipe Recipe)
    as [rows [kact [output_view [aview [bview [allocation [final
      [RowsAt [CountAt [AAt [BAt [OAt [_ [Present _]]]]]]]]]]]]]].
  set (read:=tc_view_words (source_contract_memory target) (source_subgroup_context target) (listed_memory entries)).
  assert (Valid:forall view,tc_words_valid (read view)) by (intros view i;apply tc_load_word_valid).
  set (gc:=wpip_shape plan);set (K:=wpip_count plan);set (gs:=wpi_presplit_shape gc K).
  set (a:=wpi_a_view gc (read aview));set (b:=wpi_b_view gc (read bview)).
  pose proof (wpi_selected_grid _ _ _ _ _ _ Selected) as G.
  destruct (wp_caller_complete_run native (wpi_fast (gt_a_batched (gt_operands gc)) kact rows (gt_rows_cap gc))
    gs rows kact (wpip_grid plan) _ _ Responds G
    (wpi_words_valid (gt_rows_cap gc) K a (fun r j=>Valid _ _))
    (wpi_words_valid (gps_batches gs*gt_columns gc) K b (fun r j=>Valid _ _)))
    as [actions [state [Run [Done Complete]]]].
  eexists;exists rows,kact,output_view,aview,bview,allocation,0%Z,actions,state.
  split;[exact (conj RowsAt (conj CountAt (conj AAt (conj BAt OAt))))|split;[exact Present|]].
  split.
  - destruct rows as [|rows'];[left;eapply wp_run_empty_rows;exact Run|right;split;[lia|exact Run]].
  - split;[exact Done|];split;[apply byte_memory_equiv_refl|exact Complete].
Qed.

(** ** The direct TF32 [wgmma] convolution stage (study/compiler_requests/h100-wgmma-conv).
    [source_api_tf32_wgmma_conv_refinement_views_at] is the single-stage refinement of a bias-free convolution stage
    whose emission selects the direct [wgmma] convolution kernel (emit/WgmmaConvPrinter.v, [wc_native_plan_of]), with
    the caller views fixed at the recipe's positions: the source writes the declared conv chain [tg_source_chain] at
    every active output, and every word a run of the machine (spec/machine/WgmmaConvContraction.v) publishes is at an
    active output and is the source word or within [tg_output_budget_at params] FP32 units of it
    (analyses/numerics/WgmmaConvNumerics.v), under the [wgmma] device premise at an admissible profile [params].

    [wc_stage_result] writes the log of an exhausted convolution run into
    the caller's output view. [wc_stage_relation] requires the same log to
    cover each active row and spatial position. Its per-word budget applies
    to that log under the selected plan's operand precondition. *)
Theorem source_api_tf32_wgmma_conv_refinement_views_at : forall params,wg_profile_admissible params -> tc_profile_admissible params ->
  forall target (session:source_session target) bits sites source function plan values entries native,
  wgmma_tf32_numerical_conformance params native ->
  let original:=source_api_native_origin target session in
  wc_native_plan_of (Some original) bits (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session))
    sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  forall recipe,tg_check_recipe function=Some recipe -> tg_bias (tgr_shape recipe)=false ->
  let s:=wcp_shape plan in let g:=wcp_geometry plan in let grid:=wcp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview allocation final,
  nth_error values (tgr_rows_position recipe)=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  argument_view values (tgr_input_position recipe)=Some xview /\
  argument_view values (tgr_weight_position recipe)=Some wview /\
  argument_view values (tgr_output_position recipe)=Some output_view /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (tg_value_payload s cfg context memory xview wview xview) (seq 0 (rows*tg_out_plane s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  ((0<rows)%nat -> forall base actions state,wc_base_validb s base=true ->
    wc_run native s g rows (wc_plan s grid base) grid w x actions wc_initial state ->
    forall idx word,In (idx,word) (wc_log state) ->
      (idx<rows*tg_out_plane s)%nat /\
      let r:=(idx/tg_out_plane s)%nat in
      tc_output_related (tg_output_budget_at params s w x (r/tg_out_channels s) (r mod tg_out_channels s) (idx mod tg_out_plane s))
        (tg_source_chain s w x (r/tg_out_channels s) (r mod tg_out_channels s) (idx mod tg_out_plane s)) word).
Proof.
  intros params WgAdmissible Admissible target session bits sites source function plan values entries native Conforming original
    Selected BoundPlan Input recipe Given NoBias s g grid cfg context memory.
  destruct (wc_native_plan_requires_recipe _ _ _ _ _ _ Selected)
    as [actual [found [Origin [Bits [Requested [Found [Matches [Flag [Gate [ShapeIs [GeometryIs [VolumeFree [block [gridz
      [input_extent [weight_extent [output_extent [bias_extent [Dimensions [Block [GridPositive [GridIs [InputExtent [WeightExtent
      [OutputExtent [BiasExtent Site]]]]]]]]]]]]]]]]]]]]]]]]]].
  injection Origin as <-.
  rewrite Given in Found;injection Found as Same;subst found;rename Given into Recipe.
  fold s in ShapeIs;clearbody s;subst s.
  destruct (tg_check_recipe_sound _ _ Recipe) as [Decoded SourceRecipe].
  destruct (tg_source_recipe_sound _ _ _ _ _ _ _ _ _ SourceRecipe)
    as [Described [Ids [SourceShape [SourceChecked [InputPosition [WeightPosition [OutputPosition [RowsPosition [Views
      [RowsAt BiasPosition]]]]]]]]]].
  set (syntax:=tgr_syntax recipe) in *;set (ids:=tgr_ids recipe) in *;set (s:=tgr_shape recipe) in *;assert (SIs:tgr_shape recipe=s) by reflexivity;clearbody s.
  pose proof (tg_source_checkb_sound _ _ _ SourceChecked) as Facts.
  pose proof (tg_shape_validb_facts _ (tgf_shape _ _ _ Facts)) as Shape.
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
  (* Views; without a bias the bias view is the input view. *)
  rewrite SameParameters in Flag;apply wf_noalias_mask_selected in Flag.
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment InputView) as [xview [Hx _]].
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment WeightView) as [wview [Hw _]].
  assert (Hb:tg_bias s=true -> argument_environment arguments (tgi_bias ids)=Some (FloatingMemrefBinding Binary32 xview))
    by (rewrite NoBias;intros X;discriminate X).
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment OutputView) as [output_view [ViewBound _]].
  destruct (wf_position_from_sound _ _ _ _ OutputPosition) as [_ [out_type ViewAt]];rewrite Nat.sub_0_r in ViewAt.
  destruct (ParameterEnvironment _ _ _ ViewAt) as [view_binding [ViewValue ViewKnown]].
  rewrite ViewBound in ViewKnown;injection ViewKnown as <-.
  assert (Output:argument_view values (tgr_output_position recipe)=Some output_view)
    by (unfold argument_view;rewrite ViewValue;reflexivity).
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
    output_view xview wview xview rows budget [] final Contract Flag ParameterEnvironment Output ContextChecked Hx Hw Hb RowsKnown
    ltac:(lia) Sizes Run) as [_ [allocation [Present Bytes]]].
  set (n:=Z.to_nat rows).
  assert (Seq:Z.to_nat (rows*Z.of_nat (tg_out_plane s))=(n*tg_out_plane s)%nat) by (unfold n;lia).
  rewrite Seq in Bytes.
  assert (InputArgument:argument_view values (tgr_input_position recipe)=Some xview).
  { destruct (wf_position_from_sound _ _ _ _ InputPosition) as [_ [in_type InputAt]];rewrite Nat.sub_0_r in InputAt.
    destruct (ParameterEnvironment _ _ _ InputAt) as [input_binding [InputValue InputKnown]].
    rewrite Hx in InputKnown;injection InputKnown as <-;unfold argument_view;rewrite InputValue;reflexivity. }
  assert (WeightArgument:argument_view values (tgr_weight_position recipe)=Some wview).
  { destruct (wf_position_from_sound _ _ _ _ WeightPosition) as [_ [weight_type WeightAt]];rewrite Nat.sub_0_r in WeightAt.
    destruct (ParameterEnvironment _ _ _ WeightAt) as [weight_binding [WeightValue WeightKnown]].
    rewrite Hw in WeightKnown;injection WeightKnown as <-;unfold argument_view;rewrite WeightValue;reflexivity. }
  pose proof RowsValue as RowsArgument.
  replace rows with (Z.of_nat n) in RowsArgument by (unfold n;lia).
  exists n,output_view,xview,wview,allocation,final.
  split;[exact RowsArgument|split;[exact InputArgument|split;[exact WeightArgument|split;[exact Output|]]]].
  split;[exact Execute|split;[exact Present|split]].
  { rewrite <-(tg_reference_cells_ext (tg_source_payload ids s cfg context memory xview wview xview)
      (tg_value_payload s cfg context memory xview wview xview)).
    - exact Bytes.
    - intros o _;unfold tg_source_payload,tg_value_payload,tg_value_word;f_equal.
      exact (tg_source_word_value syntax ids s cfg context memory xview wview xview o Facts). }
  (* The machine. *)
  assert (Valid:forall view,tc_words_valid (tc_view_words cfg context memory view))
    by (intros view i;apply tc_load_word_valid).
  assert (ShapeValid:tg_shape_validb s=true) by exact (tgf_shape _ _ _ Facts).
  cbv zeta.
  intros _ base actions state _ Runs idx word Logged.
  exact (wc_initial_run_outputs_related_at params Admissible native s g n (wc_plan s grid base) grid _ _ actions state ShapeValid
    (Valid wview) (Valid xview) Conforming Runs idx word Logged).
Qed.

Lemma wc_recipe_shape_valid : forall function recipe,tg_check_recipe function=Some recipe ->
  tg_shape_validb (tgr_shape recipe)=true.
Proof.
  intros function recipe Recipe.
  destruct (tg_check_recipe_sound _ _ Recipe) as [Decoded SourceRecipe].
  destruct (tg_source_recipe_sound _ _ _ _ _ _ _ _ _ SourceRecipe) as [_ [_ [_ [SourceChecked _]]]].
  exact (tgf_shape _ _ _ (tg_source_checkb_sound _ _ _ SourceChecked)).
Qed.

Lemma wc_selected_shape_valid : forall origin bits flags sites function plan,
  wc_native_plan_of origin bits flags sites function=Some plan -> tg_shape_validb (wcp_shape plan)=true.
Proof.
  intros origin bits flags sites function plan Selected.
  destruct (wc_native_plan_requires_recipe _ _ _ _ _ _ Selected)
    as [_ [recipe [_ [_ [_ [Found [_ [_ [_ [ShapeIs _]]]]]]]]]].
  rewrite ShapeIs; exact (wc_recipe_shape_valid _ _ Found).
Qed.

(** The guard-free kernel ([contraction.tf32_wgmma [grid] ["conv-premised"]], [wcp_guard_free plan = true],
    spec/machine/WgmmaConvUnguarded.v; tf32-input-precondition): the same statement for every run of the guard-free
    machine, under the caller's input-range precondition on the words the stage reads ([wcf_words_in_range]: every
    input and weight word a TF32 word, zero or normal, of magnitude below [2^56]). Nothing is stated for inputs
    outside that range. *)
Theorem source_api_tf32_wgmma_conv_premised_refinement_views_at : forall params,wg_profile_admissible params ->
  tc_profile_admissible params ->
  forall target (session:source_session target) bits sites source function plan values entries native,
  wgmma_tf32_numerical_conformance params native ->
  let original:=source_api_native_origin target session in
  wc_native_plan_of (Some original) bits (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session))
    sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  forall recipe,tg_check_recipe function=Some recipe -> tg_bias (tgr_shape recipe)=false ->
  let s:=wcp_shape plan in let g:=wcp_geometry plan in let grid:=wcp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview allocation final,
  nth_error values (tgr_rows_position recipe)=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  argument_view values (tgr_input_position recipe)=Some xview /\
  argument_view values (tgr_weight_position recipe)=Some wview /\
  argument_view values (tgr_output_position recipe)=Some output_view /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (tg_value_payload s cfg context memory xview wview xview) (seq 0 (rows*tg_out_plane s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  (wcf_words_in_range w -> wcf_words_in_range x ->
    (0<rows)%nat -> forall base actions state,wc_base_validb s base=true ->
    wcf_run native s g rows (wc_plan s grid base) grid w x actions wc_initial state ->
    forall idx word,In (idx,word) (wc_log state) ->
      (idx<rows*tg_out_plane s)%nat /\
      let r:=(idx/tg_out_plane s)%nat in
      tc_output_related (tg_output_budget_at params s w x (r/tg_out_channels s) (r mod tg_out_channels s) (idx mod tg_out_plane s))
        (tg_source_chain s w x (r/tg_out_channels s) (r mod tg_out_channels s) (idx mod tg_out_plane s)) word).
Proof.
  intros params WgAdmissible Admissible target session bits sites source function plan values entries native Conforming original
    Selected BoundPlan Input recipe Given NoBias s g grid cfg context memory.
  destruct (source_api_tf32_wgmma_conv_refinement_views_at params WgAdmissible Admissible target session bits sites source function
    plan values entries native Conforming Selected BoundPlan Input recipe Given NoBias)
    as [rows [output_view [xview [wview [allocation [final [RowsAt [XAt [WAt [OAt [Execute [Present [Final _]]]]]]]]]]]]].
  pose proof (wc_selected_shape_valid _ _ _ _ _ _ Selected) as ShapeValid.
  exists rows,output_view,xview,wview,allocation,final.
  do 7 (split;[assumption|]).
  cbv zeta;intros W X _ base actions state _ Run.
  exact (wcf_initial_run_outputs_related_at params Admissible native s g rows (wc_plan s grid base) grid _ _ actions state
    ShapeValid (fun i=>tc_load_word_valid _ _ _ _ _) (fun i=>tc_load_word_valid _ _ _ _ _) Conforming W X Run).
Qed.
(** The documented-derived H100 instance. *)
Theorem source_api_tf32_wgmma_conv_premised_refinement_views_documented :
  forall target (session:source_session target) bits sites source function plan values entries native,
  h100_wgmma_tf32_documented_conformance native ->
  let original:=source_api_native_origin target session in
  wc_native_plan_of (Some original) bits (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session))
    sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  forall recipe,tg_check_recipe function=Some recipe -> tg_bias (tgr_shape recipe)=false ->
  let s:=wcp_shape plan in let g:=wcp_geometry plan in let grid:=wcp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview allocation final,
  nth_error values (tgr_rows_position recipe)=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  argument_view values (tgr_input_position recipe)=Some xview /\
  argument_view values (tgr_weight_position recipe)=Some wview /\
  argument_view values (tgr_output_position recipe)=Some output_view /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (tg_value_payload s cfg context memory xview wview xview) (seq 0 (rows*tg_out_plane s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  (wcf_words_in_range w -> wcf_words_in_range x ->
    (0<rows)%nat -> forall base actions state,wc_base_validb s base=true ->
    wcf_run native s g rows (wc_plan s grid base) grid w x actions wc_initial state ->
    forall idx word,In (idx,word) (wc_log state) ->
      (idx<rows*tg_out_plane s)%nat /\
      let r:=(idx/tg_out_plane s)%nat in
      tc_output_related (tg_output_budget_at wgmma_tf32_documented_parameters s w x (r/tg_out_channels s)
        (r mod tg_out_channels s) (idx mod tg_out_plane s))
        (tg_source_chain s w x (r/tg_out_channels s) (r mod tg_out_channels s) (idx mod tg_out_plane s)) word).
Proof.
  intros target session bits sites source function plan values entries native Conforming.
  destruct (wc_split_profile_admissible _ wgmma_documented_split_admissible) as [Wg Tc].
  exact (source_api_tf32_wgmma_conv_premised_refinement_views_at _ Wg Tc target session bits sites source function plan values
    entries native Conforming).
Qed.

(** ** The volumetric im2col kernel ([wc3_volumeb]; spec/machine/WgmmaConvVolume.v, approved 2026-11-18)
    The plan of a volumetric shape (more than one input depth plane) runs the machine of volumetric outputs, guard-free.
    The same statement as the guard-free 2D kernel, for every run of [wcv_run], under the same input-range
    precondition. A volumetric plan is guard-free ([wc_volume_plan_free]). *)
Lemma wc_volume_plan_free : forall origin bits flags sites function plan,
  wc_native_plan_of origin bits flags sites function=Some plan -> wc3_volumeb (wcp_shape plan)=true ->
  wcp_guard_free plan=true.
Proof.
  intros origin bits flags sites function plan Selected Volume.
  destruct (wc_native_plan_requires_recipe _ _ _ _ _ _ Selected)
    as [_ [recipe [_ [_ [_ [_ [_ [_ [_ [ShapeIs [_ [VolumeFree _]]]]]]]]]]]].
  rewrite ShapeIs in Volume;exact (VolumeFree Volume).
Qed.
Theorem source_api_tf32_wgmma_conv_volume_refinement_views_at : forall params,wg_profile_admissible params ->
  tc_profile_admissible params ->
  forall target (session:source_session target) bits sites source function plan values entries native,
  wgmma_tf32_numerical_conformance params native ->
  let original:=source_api_native_origin target session in
  wc_native_plan_of (Some original) bits (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session))
    sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  forall recipe,tg_check_recipe function=Some recipe -> tg_bias (tgr_shape recipe)=false ->
  let s:=wcp_shape plan in let g:=wcp_geometry plan in let grid:=wcp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview allocation final,
  nth_error values (tgr_rows_position recipe)=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  argument_view values (tgr_input_position recipe)=Some xview /\
  argument_view values (tgr_weight_position recipe)=Some wview /\
  argument_view values (tgr_output_position recipe)=Some output_view /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (tg_value_payload s cfg context memory xview wview xview) (seq 0 (rows*tg_out_plane s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  (wcf_words_below (wcf_weight_words s) w -> wcf_words_below (wcf_input_words s rows) x ->
    forall base actions state,
    wcv_run native s rows (wc_plan s grid base) grid w x actions wc_initial state ->
    forall idx word,In (idx,word) (wc_log state) ->
      (idx<rows*tg_out_plane s)%nat /\
      let r:=(idx/tg_out_plane s)%nat in
      tc_output_related (tg_output_budget_at params s w x (r/tg_out_channels s) (r mod tg_out_channels s) (idx mod tg_out_plane s))
        (tg_source_chain s w x (r/tg_out_channels s) (r mod tg_out_channels s) (idx mod tg_out_plane s)) word).
Proof.
  intros params WgAdmissible Admissible target session bits sites source function plan values entries native Conforming original
    Selected BoundPlan Input recipe Given NoBias s g grid cfg context memory.
  destruct (source_api_tf32_wgmma_conv_refinement_views_at params WgAdmissible Admissible target session bits sites source function
    plan values entries native Conforming Selected BoundPlan Input recipe Given NoBias)
    as [rows [output_view [xview [wview [allocation [final [RowsAt [XAt [WAt [OAt [Execute [Present [Final _]]]]]]]]]]]]].
  pose proof (wc_selected_shape_valid _ _ _ _ _ _ Selected) as ShapeValid.
  exists rows,output_view,xview,wview,allocation,final.
  do 7 (split;[assumption|]).
  cbv zeta;intros W X base actions state Run idx word Logged.
  exact (wcv_initial_run_outputs_related_at params Admissible native s rows (wc_plan s grid base) grid _ _ actions state ShapeValid
    (fun i=>tc_load_word_valid _ _ _ _ _) (fun i=>tc_load_word_valid _ _ _ _ _) W X Conforming Run idx word Logged).
Qed.
(** The documented-derived H100 instance. *)
Theorem source_api_tf32_wgmma_conv_volume_refinement_views_documented :
  forall target (session:source_session target) bits sites source function plan values entries native,
  h100_wgmma_tf32_documented_conformance native ->
  let original:=source_api_native_origin target session in
  wc_native_plan_of (Some original) bits (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session))
    sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  forall recipe,tg_check_recipe function=Some recipe -> tg_bias (tgr_shape recipe)=false ->
  let s:=wcp_shape plan in let g:=wcp_geometry plan in let grid:=wcp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview allocation final,
  nth_error values (tgr_rows_position recipe)=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  argument_view values (tgr_input_position recipe)=Some xview /\
  argument_view values (tgr_weight_position recipe)=Some wview /\
  argument_view values (tgr_output_position recipe)=Some output_view /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (tg_value_payload s cfg context memory xview wview xview) (seq 0 (rows*tg_out_plane s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  (wcf_words_below (wcf_weight_words s) w -> wcf_words_below (wcf_input_words s rows) x ->
    forall base actions state,
    wcv_run native s rows (wc_plan s grid base) grid w x actions wc_initial state ->
    forall idx word,In (idx,word) (wc_log state) ->
      (idx<rows*tg_out_plane s)%nat /\
      let r:=(idx/tg_out_plane s)%nat in
      tc_output_related (tg_output_budget_at wgmma_tf32_documented_parameters s w x (r/tg_out_channels s)
        (r mod tg_out_channels s) (idx mod tg_out_plane s))
        (tg_source_chain s w x (r/tg_out_channels s) (r mod tg_out_channels s) (idx mod tg_out_plane s)) word).
Proof.
  intros target session bits sites source function plan values entries native Conforming.
  destruct (wc_split_profile_admissible _ wgmma_documented_split_admissible) as [Wg Tc].
  exact (source_api_tf32_wgmma_conv_volume_refinement_views_at _ Wg Tc target session bits sites source function plan values
    entries native Conforming).
Qed.

(** The run of a plan's machine: the volumetric machine for a volumetric plan, else the guarded or guard-free 2D
    machine ([wcx_run]). *)
Definition wcy_run native (plan:wc_print_plan) s g rows mplan grid w x actions state : Prop :=
  if wc3_volumeb s then wcv_run native s rows mplan grid w x actions wc_initial state
  else wcx_run native (wcp_guard_free plan) s g rows mplan grid w x actions state.

(** Every read of a guard-free planar or volumetric run is covered by the
    active batches and the real weight channels and terms. *)
Definition wc_stage_precondition := wcf_precondition.

Definition wc_stage_result native target (plan:wc_print_plan) (recipe:tg_recipe) values entries result : Prop :=
  let s:=wcp_shape plan in let g:=wcp_geometry plan in let grid:=wcp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview allocation base actions state,
  tg_stage_views recipe values rows output_view xview wview /\
  memory (view_allocation output_view)=Some allocation /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  ((state=wc_initial /\ actions=[]) \/ (0<rows)%nat /\ wc_print_base_validb plan base=true /\
    wcy_run native plan s g rows (wc_print_descriptors plan base) grid w x actions state) /\
  wc_schedule_exhausted (if wc3_volumeb s then wcv_tiles s rows else wc_tiles s g rows) grid state /\
  byte_memory_equiv result (wp_log_memory cfg memory output_view allocation (wc_log state)) /\
  wg_stage_covered rows (tg_out_plane s) (wc_log state).

(** The relation of [wp_stage_relation]'s log form over the convolution's views and chain. *)
Definition wc_stage_relation params target (plan:wc_print_plan) (recipe:tg_recipe) values entries source result : Prop :=
  let s:=wcp_shape plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview allocation (log:list (nat*Z)),
  tg_stage_views recipe values rows output_view xview wview /\
  memory (view_allocation output_view)=Some allocation /\
  byte_memory_equiv source (tc_stage_memory memory output_view allocation (rows*tg_out_plane s)
    (tg_value_payload s cfg context memory xview wview xview)) /\
  (byte_memory_equiv result (wp_log_memory cfg memory output_view allocation log) /\
   wg_stage_covered rows (tg_out_plane s) log) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  wc_stage_precondition (wcp_guard_free plan) s rows w x ->
  forall idx word,In (idx,word) log -> (idx<rows*tg_out_plane s)%nat /\
    let r:=(idx/tg_out_plane s)%nat in let b:=(r/tg_out_channels s)%nat in let oc:=(r mod tg_out_channels s)%nat in
    let j:=(idx mod tg_out_plane s)%nat in
    tc_output_related (tg_output_budget_at params s w x b oc j) (tg_source_chain s w x b oc j) word.

Definition wc_mixed_stage params native target (component:source_pipeline_component target) plan recipe : mixed_pipeline_stage target :=
  {|mixed_stage_component:=component;mixed_stage_result:=wc_stage_result native target plan recipe;
    mixed_stage_relation:=wc_stage_relation params target plan recipe;
    mixed_stage_condition:=fun _ _=>True|}.

Lemma wc_pipeline_plan_premises : forall target component plan recipe,
  wc_pipeline_plan target component=Some (plan,recipe) ->
  let session:=pipeline_session _ component in let original:=source_api_native_origin target session in
  exists sites function,
  wc_native_plan_of (Some original) (tc_pipeline_bits target)
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan /\
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session)
    (stage_source _ _ _ _ _ (pipeline_handle _ component))=Some sites /\
  tg_check_recipe function=Some recipe.
Proof.
  intros target component plan recipe Planned session original;unfold wc_pipeline_plan in Planned.
  destruct (wp_pipeline_targetb target);[|discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|] eqn:Sites;[|discriminate].
  destruct (normalized_single_function _) as [function|];[|discriminate].
  destruct (wc_native_plan_of _ _ _ _ _) as [found|] eqn:Selected;[|discriminate].
  destruct (tg_check_recipe function) as [checked|] eqn:Recipe;[|discriminate].
  injection Planned as <- <-.
  exists sites,function;split;[first [exact Selected|reflexivity]|split;[first [exact Sites|reflexivity]|first [exact Recipe|reflexivity]]].
Qed.

Theorem wc_mixed_stage_sound : forall params,wg_profile_admissible params -> tc_profile_admissible params ->
  forall native target component plan recipe,
  wgmma_tf32_numerical_conformance params native ->
  wc_pipeline_plan target component=Some (plan,recipe) -> tg_bias (tgr_shape recipe)=false ->
  mixed_stage_sound target (wc_mixed_stage params native target component plan recipe).
Proof.
  intros params WgAdmissible Admissible native target component plan recipe Conforming Planned NoBias values entries result Caller _
    Result.
  destruct (wc_pipeline_plan_premises _ _ _ _ Planned) as [sites [function [Selected [Sites Recipe]]]].
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct (source_api_tf32_wgmma_conv_refinement_views_at params WgAdmissible Admissible target (pipeline_session _ component) _
    sites _ function plan values entries native Conforming Selected Sites Input recipe Recipe NoBias)
    as [rows [output_view [xview [wview [allocation [final [RowsAt [XAt [WAt [OAt [Execute [Present [Final Machine]]]]]]]]]]]]].
  cbn [wc_mixed_stage mixed_stage_result] in Result.
  destruct Result as [rows' [output_view' [xview' [wview' [allocation' [base [actions [state
    [Views [Present' [Run [_ [Equal Covered]]]]]]]]]]]]].
  destruct (tg_stage_views_unique _ _ _ _ _ _ _ _ _ _ (conj RowsAt (conj XAt (conj WAt OAt))) Views) as [-> [-> [-> ->]]].
  rewrite Present in Present';injection Present' as <-.
  destruct (pipeline_component_source_execution _ _ _ _ _ Caller Execute) as [source [Outcome Source]].
  exists source;split;[exact Outcome|split].
  - exists rows,output_view,xview,wview,allocation,(wc_log state).
    split;[exact (conj RowsAt (conj XAt (conj WAt OAt)))|split;[exact Present|split;[|split;[exact (conj Equal Covered)|]]]].
    + eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact Source|].
      eapply byte_memory_equiv_trans;[apply caller_result_equiv;exact Final|].
      apply tc_stage_memory_caller_result;exact Present.
    + cbv zeta;intros Pre idx word Logged.
      destruct Run as [[Initial _]|[Rows [Base Runs]]];[subst state;contradiction|].
      unfold wcy_run in Runs;destruct (wc3_volumeb (wcp_shape plan)) eqn:Volume.
      * destruct (Pre (wc_volume_plan_free _ _ _ _ _ _ Selected Volume)) as [W X].
        destruct (source_api_tf32_wgmma_conv_volume_refinement_views_at params WgAdmissible Admissible target
          (pipeline_session _ component) _ sites _ function plan values entries native Conforming Selected Sites Input recipe Recipe
          NoBias) as [rows2 [output_view2 [xview2 [wview2 [allocation2 [final2 [RowsAt2 [XAt2 [WAt2 [OAt2 [_ [_ [_ VMachine]]]]]]]]]]]]].
        destruct (tg_stage_views_unique _ _ _ _ _ _ _ _ _ _ (conj RowsAt (conj XAt (conj WAt OAt)))
          (conj RowsAt2 (conj XAt2 (conj WAt2 OAt2)))) as [E1 [E2 [E3 E4]]].
        subst rows2 output_view2 xview2 wview2.
        rewrite (wc_print_descriptors_one_tile plan base (wc_two_tile_planar plan Volume)) in Runs.
        exact (VMachine W X base actions state Runs idx word Logged).
      * (* any descriptor plan: the numerical theorem quantifies over the plan *)
        exact (wc_initial_run_outputs_related_at params Admissible native _ _ rows _ _ _ _ actions state
          (wc_selected_shape_valid _ _ _ _ _ _ Selected) (fun i=>tc_load_word_valid _ _ _ _ _)
          (fun i=>tc_load_word_valid _ _ _ _ _) Conforming (wcx_run_guarded_below _ _ _ _ _ _ _ _ _ _ _
          (fun i=>tc_load_word_valid _ _ _ _ _) (fun i=>tc_load_word_valid _ _ _ _ _) Pre Runs) idx word Logged).
  - eapply memory_initialized_extension_trans;[apply wp_log_memory_extension;exact Present|].
    apply initialized_extension_equiv,byte_memory_equiv_sym;exact Equal.
Qed.
(** Progress uses an exhausted schedule and the actual output log. *)
Theorem wc_mixed_stage_progress : forall params,wg_profile_admissible params -> tc_profile_admissible params ->
  forall native target component plan recipe,
  wgmma_tf32_numerical_conformance params native -> wgmma_tf32_native_responds native ->
  wc_pipeline_plan target component=Some (plan,recipe) -> tg_bias (tgr_shape recipe)=false ->
  mixed_stage_progress target (wc_mixed_stage params native target component plan recipe).
Proof.
  intros params WgAdmissible Admissible native target component plan recipe Conforming Responds Planned NoBias values entries Caller Cond.
  destruct (wc_pipeline_plan_premises _ _ _ _ Planned) as [sites [function [Selected [Sites Recipe]]]].
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct (source_api_tf32_wgmma_conv_refinement_views_at params WgAdmissible Admissible target (pipeline_session _ component) _
    sites _ function plan values entries native Conforming Selected Sites Input recipe Recipe NoBias)
    as [rows [output_view [xview [wview [allocation [final [RowsAt [XAt [WAt [OAt [_ [Present _]]]]]]]]]]]].
  set (read:=tc_view_words (source_contract_memory target) (source_subgroup_context target) (listed_memory entries)).
  assert (Valid:forall view,tc_words_valid (read view)) by (intros view i;apply tc_load_word_valid).
  set (c:=plan);set (s:=wcp_shape c);set (g:=wcp_geometry c);set (grid:=wcp_grid c).
  destruct (wc_selected_geometry _ _ _ _ _ _ Selected) as [Printed [Geom G]].
  fold c s g grid in Printed,Geom,G. pose proof (wc_printed_channels _ Printed) as OC.
  pose proof (wc_checked_zero_base _ Printed) as Base.
  assert (Base2:wc_print_base_validb c 0=true)
    by (unfold wc_print_base_validb;destruct (wc_two_tileb c);[exact wc2_zero_base|exact Base]).
  assert (Real:exists acts st,wcy_run native c s g rows (wc_print_descriptors c 0) grid (read wview) (read xview) acts st /\
    wc_schedule_exhausted (if wc3_volumeb s then wcv_tiles s rows else wc_tiles s g rows) grid st /\
    wg_stage_covered rows (tg_out_plane s) (wc_log st)).
  { unfold wcy_run;destruct (wc3_volumeb s) eqn:Vol.
    - rewrite (wc_print_descriptors_one_tile c 0 (wc_two_tile_planar c Vol)).
      exact (wc_volume_complete_run native s rows grid (read wview) (read xview) Responds (Valid _) (Valid _) G OC).
    - unfold wc_print_descriptors;destruct (wc_two_tileb c).
      + (* the two-tile descriptors (wc2_plan): the construction of [wc_planar_complete_run], whose images exist at
           the plan's addresses ([wc2_raw_images], [wc2_rounded_images]) *)
        assert (Geo:wc_geometry_validb g=true) by (rewrite Geom;apply wc_selected_geometry_valid).
        assert (Plane:tg_out_plane s=tg_out_h s*tg_out_w s) by (apply wc_printed_plane;assumption).
        set (w:=read wview);set (x:=read xview);set (mplan:=wc2_plan s grid 0).
        assert (Has:exists acts final,wcx_run native (wcp_guard_free c) s g rows mplan grid w x acts final /\
          wc_schedule_exhausted (wc_tiles s g rows) grid final).
        { destruct (wcp_guard_free c).
          - apply wc_schedule_from_tiles;[exact G|]. intros t h T H.
            destruct (wc2_raw_images s grid (wc_unit_a s g rows x t h) w t h) as [a [b Images]].
            destruct (wc_instruction_table native s mplan t h a b Responds) as [v All].
            + intros m cc st M C St k K;destruct (Images st St) as [Left Right].
              rewrite Left,Right by assumption;split;[apply (wc_unit_a_valid _ _ _ _ _ _ (Valid xview))|apply wc_unit_b_valid,Valid].
            + exists a,b,v;split;[exact Images|];intros m cc M C _ _;apply All;assumption.
          - destruct (wc_schedule_from_tiles grid (wc_tiles s g rows) (wc_staged s g rows mplan w x)
              (wc_unit_values native s g rows mplan w x) (wc_unit_outputs s g rows) G)
              as [acts [fin [Runs Ended]]].
            + intros t h T H. destruct (wc2_rounded_images s g rows grid w x t h) as [a [b Images]].
              destruct (wc_guardb s g rows w x t h) eqn:Guard.
              * destruct (wc_instruction_table native s mplan t h a b Responds) as [v All].
                -- intros m cc st M C St;apply (wg_staged_step_valid (wc_unit_shape s) _ (wc_unit_a s g rows x t h)
                     (wc_unit_b s w) _ _ _ _ _ _ (wc_unit_a_valid _ _ _ _ _ _ (Valid xview)) (wc_unit_b_valid _ _ (Valid wview))
                     Images M C).
                   change (st<8*tg_steps s/8). rewrite Nat.mul_comm,Nat.div_mul by lia;exact St.
                -- exists a,b,v;split;[exact Images|];intros m cc batch M C Active Row;rewrite Guard;apply All;assumption.
              * exists a,b,(fun m cc=>tg_source_chain s w x (wc_slot_batch s g t (64*h+m)) cc
                   (wc_slot_position s g t (64*h+m))).
                split;[exact Images|];intros m cc batch M C Active Row;rewrite Guard;reflexivity.
            + exists acts,fin;split;[apply wc_publications_as_guarded_run;exact Runs|exact Ended]. }
        destruct Has as [acts [fin [Runs Ended]]]. exists acts,fin;split;[exact Runs|];split;[exact Ended|].
        exact (wc_planar_finished_covers _ _ _ _ _ _ _ _ _ _ _ Geo Plane G OC Runs Ended).
      + apply wc_planar_complete_run;[exact Responds|apply Valid|apply Valid|rewrite Geom;apply wc_selected_geometry_valid|
          apply wc_printed_plane;assumption|exact G|exact OC]. }
  destruct Real as [actions [state [Run [Done Complete]]]].
  eexists;exists rows,output_view,xview,wview,allocation,0%Z,actions,state.
  split;[exact (conj RowsAt (conj XAt (conj WAt OAt)))|split;[exact Present|]].
  split.
  - destruct rows as [|n].
    + left;unfold wcy_run in Run;destruct (wc3_volumeb s);[eapply wc_volume_run_empty|eapply wc_planar_run_empty];eassumption.
    + right;split;[lia|split;[exact Base2|exact Run]].
  - split;[exact Done|];split;[apply byte_memory_equiv_refl|exact Complete].
Qed.
(** The stage theorems at the profile of the pre-split composition ([wsp_profile_admissible]). *)
Theorem wc_mixed_stage_sound_split : forall params,wsp_profile_admissible params ->
  forall native target component plan recipe,
  wgmma_tf32_numerical_conformance params native ->
  wc_pipeline_plan target component=Some (plan,recipe) -> tg_bias (tgr_shape recipe)=false ->
  mixed_stage_sound target (wc_mixed_stage params native target component plan recipe).
Proof.
  intros params Admissible;destruct (wc_split_profile_admissible params Admissible) as [Wg Tc].
  exact (wc_mixed_stage_sound params Wg Tc).
Qed.
Theorem wc_mixed_stage_progress_split : forall params,wsp_profile_admissible params ->
  forall native target component plan recipe,
  wgmma_tf32_numerical_conformance params native -> wgmma_tf32_native_responds native ->
  wc_pipeline_plan target component=Some (plan,recipe) -> tg_bias (tgr_shape recipe)=false ->
  mixed_stage_progress target (wc_mixed_stage params native target component plan recipe).
Proof.
  intros params Admissible;destruct (wc_split_profile_admissible params Admissible) as [Wg Tc].
  exact (wc_mixed_stage_progress params Wg Tc).
Qed.

(** ** The im2col [wgmma] convolution with a general scalar epilogue fused into its accumulator store
    (emit/WgmmaConvEpiloguePrinter.v, numerics/output/WgmmaConvEpilogueRefinement.v).
    The finished convolution run publishes every active row and spatial
    position. [wce_log] applies the source epilogue to each publication at
    its output index. [wce_stage_relation] writes that complete log and
    relates its convolution words to [tg_output_budget_at params]. The
    guard-free plan uses [wc_stage_precondition] for the numerical bound. *)
Definition wce_log (word:nat->Z->Z) (log:list (nat*Z)) : list (nat*Z) :=
  map (fun entry=>(fst entry,word (fst entry) (snd entry))) log.

Lemma wce_log_complete rows cols tail log :
  wg_stage_covered rows cols log -> wg_stage_covered rows cols (wce_log tail log).
Proof.
  intros Complete r c R C;destruct (Complete r c R C) as [raw Written].
  exists (tail (r*cols+c)%nat raw);apply in_map_iff;eexists;split;[|exact Written];reflexivity.
Qed.

Definition wce_stage_result native target (plan:wce_print_plan) (recipe:tge_recipe) values entries result : Prop :=
  let s:=wcp_shape (wcep_conv plan) in let g:=wcp_geometry (wcep_conv plan) in let grid:=wcp_grid (wcep_conv plan) in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  let word:=tge_recipe_word cfg context memory values s recipe in
  exists rows output_view xview wview allocation base actions state,
  tg_stage_views (tger_conv recipe) values rows output_view xview wview /\
  memory (view_allocation output_view)=Some allocation /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  ((state=wc_initial /\ actions=[]) \/ (0<rows)%nat /\ wc_base_validb s base=true /\
    wcx_run native (wcp_guard_free (wcep_conv plan)) s g rows (wc_plan s grid base) grid w x actions state) /\
  wc_schedule_exhausted (wc_tiles s g rows) grid state /\
  byte_memory_equiv result (wp_log_memory cfg memory output_view allocation (wce_log word (wc_log state))) /\
  wg_stage_covered rows (tg_out_plane s) (wce_log word (wc_log state)).

Definition wce_stage_relation params target (plan:wce_print_plan) (recipe:tge_recipe) values entries source result : Prop :=
  let s:=wcp_shape (wcep_conv plan) in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  let word:=tge_recipe_word cfg context memory values s recipe in
  exists rows output_view xview wview allocation (log:list (nat*Z)),
  tg_stage_views (tger_conv recipe) values rows output_view xview wview /\
  memory (view_allocation output_view)=Some allocation /\
  byte_memory_equiv source (tc_stage_memory memory output_view allocation (rows*tg_out_plane s)
    (fun idx=>encode_integer (config_byte_order cfg) Store32 (word idx (tg_value_word s cfg context memory xview wview xview idx)))) /\
  (byte_memory_equiv result (wp_log_memory cfg memory output_view allocation (wce_log word log)) /\
   wg_stage_covered rows (tg_out_plane s) (wce_log word log)) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  wc_stage_precondition (wcp_guard_free (wcep_conv plan)) s rows w x ->
  forall idx published,In (idx,published) log -> (idx<rows*tg_out_plane s)%nat /\
    let r:=(idx/tg_out_plane s)%nat in let b:=(r/tg_out_channels s)%nat in let oc:=(r mod tg_out_channels s)%nat in
    let j:=(idx mod tg_out_plane s)%nat in
    tc_output_related (tg_output_budget_at params s w x b oc j) (tg_source_chain s w x b oc j) published.

Definition wce_mixed_stage params native target (component:source_pipeline_component target) plan recipe :
    mixed_pipeline_stage target :=
  {|mixed_stage_component:=component;mixed_stage_result:=wce_stage_result native target plan recipe;
    mixed_stage_relation:=wce_stage_relation params target plan recipe;
    mixed_stage_condition:=fun _ _=>True|}.

Lemma wce_pipeline_plan_premises : forall target component plan recipe,
  wce_pipeline_plan target component=Some (plan,recipe) ->
  let session:=pipeline_session _ component in let original:=source_api_native_origin target session in
  exists sites function,
  wce_native_plan_of (Some original) (tc_pipeline_bits target)
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan /\
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session)
    (stage_source _ _ _ _ _ (pipeline_handle _ component))=Some sites /\
  tge_check_recipe function=Some recipe.
Proof.
  intros target component plan recipe Planned session original;unfold wce_pipeline_plan in Planned.
  destruct (wp_pipeline_targetb target);[|discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|] eqn:Sites;[|discriminate].
  destruct (normalized_single_function _) as [function|];[|discriminate].
  destruct (wce_native_plan_of _ _ _ _ _) as [found|] eqn:Selected;[|discriminate].
  destruct (tge_check_recipe function) as [checked|] eqn:Recipe;[|discriminate].
  injection Planned as <- <-.
  exists sites,function;split;[first [exact Selected|reflexivity]|split;[first [exact Sites|reflexivity]|first [exact Recipe|reflexivity]]].
Qed.

Theorem wce_mixed_stage_sound : forall params,wg_profile_admissible params -> tc_profile_admissible params ->
  forall native target component plan recipe,
  wgmma_tf32_numerical_conformance params native ->
  wce_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_sound target (wce_mixed_stage params native target component plan recipe).
Proof.
  intros params WgAdmissible Admissible native target component plan recipe Conforming Planned values entries result Caller _
    Result.
  destruct (wce_pipeline_plan_premises _ _ _ _ Planned) as [sites [function [Selected [Sites Recipe]]]].
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct (source_api_tf32_wgmma_conv_epilogue_refinement_views_at params WgAdmissible Admissible target
    (pipeline_session _ component) _ sites _ function plan values entries native Conforming Selected Sites Input recipe Recipe)
    as [rows [output_view [xview [wview [allocation [final [RowsAt [XAt [WAt [OAt [Execute [Present [Final Machine]]]]]]]]]]]]].
  cbn [wce_mixed_stage mixed_stage_result] in Result.
  destruct Result as [rows' [output_view' [xview' [wview' [allocation' [base [actions [state
    [Views [Present' [Run [_ [Equal Covered]]]]]]]]]]]]].
  destruct (tg_stage_views_unique _ _ _ _ _ _ _ _ _ _ (conj RowsAt (conj XAt (conj WAt OAt))) Views) as [-> [-> [-> ->]]].
  rewrite Present in Present';injection Present' as <-.
  destruct (pipeline_component_source_execution _ _ _ _ _ Caller Execute) as [source [Outcome Source]].
  exists source;split;[exact Outcome|split].
  - exists rows,output_view,xview,wview,allocation,(wc_log state).
    split;[exact (conj RowsAt (conj XAt (conj WAt OAt)))|split;[exact Present|split;[|split;[exact (conj Equal Covered)|]]]].
    + eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact Source|].
      eapply byte_memory_equiv_trans;[apply caller_result_equiv;exact Final|].
      apply tc_stage_memory_caller_result;exact Present.
    + cbv zeta;intros Pre idx published Logged.
      destruct Run as [[Initial _]|[Rows [Base Runs]]];[subst state;contradiction|].
      exact (Machine Rows base actions state Base (wcx_run_guarded_below _ _ _ _ _ _ _ _ _ _ _
        (fun i=>tc_load_word_valid _ _ _ _ _) (fun i=>tc_load_word_valid _ _ _ _ _) Pre Runs) idx published Logged).
  - eapply memory_initialized_extension_trans;[apply wp_log_memory_extension;exact Present|].
    apply initialized_extension_equiv,byte_memory_equiv_sym;exact Equal.
Qed.
(** Progress uses an exhausted schedule and the actual output log. *)
Theorem wce_mixed_stage_progress : forall params,wg_profile_admissible params -> tc_profile_admissible params ->
  forall native target component plan recipe,
  wgmma_tf32_numerical_conformance params native -> wgmma_tf32_native_responds native ->
  wce_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_progress target (wce_mixed_stage params native target component plan recipe).
Proof.
  intros params WgAdmissible Admissible native target component plan recipe Conforming Responds Planned values entries Caller Cond.
  destruct (wce_pipeline_plan_premises _ _ _ _ Planned) as [sites [function [Selected [Sites Recipe]]]].
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct (source_api_tf32_wgmma_conv_epilogue_refinement_views_at params WgAdmissible Admissible target
    (pipeline_session _ component) _ sites _ function plan values entries native Conforming Selected Sites Input recipe Recipe)
    as [rows [output_view [xview [wview [allocation [final [RowsAt [XAt [WAt [OAt [_ [Present _]]]]]]]]]]]].
  set (read:=tc_view_words (source_contract_memory target) (source_subgroup_context target) (listed_memory entries)).
  assert (Valid:forall view,tc_words_valid (read view)) by (intros view i;apply tc_load_word_valid).
  set (c:=(wcep_conv plan));set (s:=wcp_shape c);set (g:=wcp_geometry c);set (grid:=wcp_grid c).
  destruct (wce_selected_geometry _ _ _ _ _ _ Selected) as [Gate [Geom G]].
  fold c s g grid in Gate,Geom,G. destruct (wc_gate_geometry _ Gate) as [Plane [OC Base]].
  assert (Geometry:wc_geometry_validb g=true) by (rewrite Geom;apply wc_selected_geometry_valid).
  destruct (wc_planar_complete_run native (wcp_guard_free c) s g rows grid (read wview) (read xview)
    Responds (Valid _) (Valid _) Geometry Plane G OC) as [actions [state [Run [Done Complete]]]].
  eexists;exists rows,output_view,xview,wview,allocation,0%Z,actions,state.
  split;[exact (conj RowsAt (conj XAt (conj WAt OAt)))|split;[exact Present|]].
  split.
  - destruct rows as [|n].
    + left;eapply wc_planar_run_empty;eassumption.
    + right;split;[lia|split;[exact Base|exact Run]].
  - split;[exact Done|];split;[apply byte_memory_equiv_refl|apply wce_log_complete;exact Complete].
Qed.
(** The stage theorems at the profile of the pre-split composition ([wsp_profile_admissible]), and the
    documented-derived H100 instances. *)
Theorem wce_mixed_stage_sound_split : forall params,wsp_profile_admissible params ->
  forall native target component plan recipe,
  wgmma_tf32_numerical_conformance params native ->
  wce_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_sound target (wce_mixed_stage params native target component plan recipe).
Proof.
  intros params Admissible;destruct (wc_split_profile_admissible params Admissible) as [Wg Tc].
  exact (wce_mixed_stage_sound params Wg Tc).
Qed.
Theorem wce_mixed_stage_progress_split : forall params,wsp_profile_admissible params ->
  forall native target component plan recipe,
  wgmma_tf32_numerical_conformance params native -> wgmma_tf32_native_responds native ->
  wce_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_progress target (wce_mixed_stage params native target component plan recipe).
Proof.
  intros params Admissible;destruct (wc_split_profile_admissible params Admissible) as [Wg Tc].
  exact (wce_mixed_stage_progress params Wg Tc).
Qed.
Theorem wce_mixed_stage_sound_documented : forall native target component plan recipe,
  h100_wgmma_tf32_documented_conformance native ->
  wce_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_sound target (wce_mixed_stage wgmma_tf32_documented_parameters native target component plan recipe).
Proof. exact (wce_mixed_stage_sound_split _ wgmma_documented_split_admissible). Qed.
Theorem wce_mixed_stage_progress_documented : forall native target component plan recipe,
  h100_wgmma_tf32_documented_conformance native -> h100_wgmma_tf32_native_responds native ->
  wce_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_progress target (wce_mixed_stage wgmma_tf32_documented_parameters native target component plan recipe).
Proof. exact (wce_mixed_stage_progress_split _ wgmma_documented_split_admissible). Qed.

(** For each folded publication the channel witnesses come from a single
    half-tile of the coupled guard-free run. *)
From Kcert.Analyses.tf32conv Require Import WgmmaConvFoldRecipe.
From Kcert.Analyses.numerics Require Import WgmmaFoldMachine.
From Kcert.Emit Require Import WgmmaConvFoldPlan.
From Kcert.Numerics.output Require Import WgmmaConvFoldRefinement.

Definition wci_memory_log s m word log :=
  map (fun entry=> (Z.to_nat (fst entry),snd entry)) (wc_store_log s (wci_store m) word log).

(** Every output word of the stage's H parity (and W parity, for a phase store) is written. A fold store's
    output row [r] is computed by its folded rows [2r] and [2r + 1] (W parity [w mod 2]). *)
Definition wci_stage_covered (m:wci_map) rows (log:list (nat*Z)) :=
  match wci_nhwc m with
  | Some channels=>forall r position,(r<rows)%nat -> (Z.of_nat position<wci_width m)%Z ->
      exists word,In (Z.to_nat (wci_nhwc_address (wci_width m) channels (Z.of_nat r) (Z.of_nat position)),word) log
  | None=>
  forall r h w,(0<=h<wci_height m)%Z -> (0<=w<wci_width m)%Z -> wc_phase_y (wci_layout m)=(h mod 2)%Z ->
  (if wci_fold m then (2*r+Z.to_nat (w mod 2)<rows)%nat
   else (r<rows)%nat /\ wc_phase_x (wci_layout m)=(w mod 2)%Z) ->
  exists word,In (Z.to_nat ((Z.of_nat r*wci_height m+h)*wci_width m+w),word) log
  end.

Lemma wci_memory_complete s m rows tail log :
  wci_map_validb s m=true -> wg_stage_covered rows (tg_out_plane s) log ->
  wci_stage_covered m rows (wci_memory_log s m tail log).
Proof.
  intros V Complete. unfold wci_stage_covered.
  destruct (wci_nhwc m) as [channels|] eqn:Mode.
  { intros row pos R P.
    destruct (wci_nhwc_valid s m channels V Mode) as [_ [_ [_ [Width _]]]].
    rewrite Width in P. assert (Position:(pos<tg_out_plane s)%nat) by lia.
    destruct (Complete row pos R Position) as [raw Published].
    exists (tail (tg_output_index s row pos) raw).
    unfold wci_memory_log. apply in_map_iff.
    exists (wci_nhwc_address (wci_width m) channels (Z.of_nat row) (Z.of_nat pos),
      tail (tg_output_index s row pos) raw). split;[reflexivity|].
    unfold wc_store_log. apply in_flat_map. exists (tg_output_index s row pos,raw);split;[exact Published|].
    unfold wc_store_index,wci_store,tg_output_index. rewrite Mode.
    destruct (wg_cover_digits _ row _ Position) as [Div Mod]. rewrite Div,Mod. simpl;auto. }
  intros r h w H W Y Rows.
  destruct (wci_fold m) eqn:Fold.
  - destruct (wci_fold_log_cover s m rows tail log r h w V Fold Rows H W Y Complete) as [raw Written].
    exists raw;apply in_map_iff;eexists;split;[|exact Written];reflexivity.
  - destruct Rows as [R X].
    destruct (wci_phase_log_cover s m rows tail log r h w V R H W Y X Complete) as [raw Written].
    exists raw;apply in_map_iff;eexists;split;[|unfold wci_store;rewrite Mode,Fold;exact Written];reflexivity.
Qed.

Definition wci_stage_result native target (plan:wci_print_plan) (ir:wci_recipe) values entries result : Prop :=
  let recipe:=wcir_ep ir in let m:=wcir_map ir in let s:=tgr_shape (tger_conv recipe) in let g:=wcp_geometry (wcep_conv (wcip_ep plan)) in let grid:=wcp_grid (wcep_conv (wcip_ep plan)) in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  let word:=tge_recipe_word cfg context memory values s recipe in
  exists rows output_view xview wview allocation base actions state,
  tg_stage_views (tger_conv recipe) values rows output_view xview wview /\
  memory (view_allocation output_view)=Some allocation /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  ((state=wc_initial /\ actions=[]) \/ (0<rows)%nat /\ wc_base_validb s base=true /\
    wcx_run native (wcp_guard_free (wcep_conv (wcip_ep plan))) s g rows (wc_plan s grid base) grid w x actions state) /\
  wc_schedule_exhausted (wc_tiles s g rows) grid state /\
  byte_memory_equiv result (wp_log_memory cfg memory output_view allocation (wci_memory_log s m word (wc_log state))) /\
  wci_stage_covered m rows (wci_memory_log s m word (wc_log state)).

Definition wci_stage_relation params target (plan:wci_print_plan) (ir:wci_recipe) values entries source result : Prop :=
  let recipe:=wcir_ep ir in let m:=wcir_map ir in let s:=tgr_shape (tger_conv recipe) in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  let word:=tge_recipe_word cfg context memory values s recipe in
  exists rows output_view xview wview allocation (log:list (nat*Z)),
  tg_stage_views (tger_conv recipe) values rows output_view xview wview /\
  memory (view_allocation output_view)=Some allocation /\
  byte_memory_equiv source (wci_reference s m cfg context memory values recipe output_view xview wview allocation rows) /\
  (byte_memory_equiv result (wp_log_memory cfg memory output_view allocation (wci_memory_log s m word log)) /\
   wci_stage_covered m rows (wci_memory_log s m word log)) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  wc_stage_precondition (wcp_guard_free (wcep_conv (wcip_ep plan))) s rows w x ->
  (forall idx raw,In (idx,raw) log -> wc_published_related params s w x rows idx raw) /\
  forall address stored,In (address,stored) (wc_store_log s (wci_store m) word log) ->
    exists idx raw,In (idx,raw) log /\ wc_store_index s (wci_store m) idx=Some address /\
      stored=word idx raw /\ wc_published_related params s w x rows idx raw.

Definition wci_mixed_stage params native target (component:source_pipeline_component target) plan recipe :
    mixed_pipeline_stage target :=
  {|mixed_stage_component:=component;mixed_stage_result:=wci_stage_result native target plan recipe;
    mixed_stage_relation:=wci_stage_relation params target plan recipe;
    mixed_stage_condition:=fun _ _=>True|}.

Lemma wci_pipeline_plan_premises target component plan r :
  wci_pipeline_plan target component=Some (plan,r) ->
  let session:=pipeline_session _ component in let original:=source_api_native_origin target session in
  exists sites f,wci_native_plan_of (Some original) (tc_pipeline_bits target)
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites f=Some (plan,r) /\
    contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session)
      (stage_source _ _ _ _ _ (pipeline_handle _ component))=Some sites.
Proof.
  intros H session original;unfold wci_pipeline_plan in H. destruct (wp_pipeline_targetb target);[|discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|] eqn:Sites;[|discriminate].
  destruct (normalized_single_function _) as [f|];[|discriminate].
  destruct (pipeline_native_dimensions _ component) as [dims|];[|discriminate].
  exists sites,(wci_scheduled_function dims f);split;assumption || reflexivity.
Qed.

Theorem wci_mixed_stage_sound : forall params,wg_profile_admissible params -> tc_profile_admissible params ->
  forall native target component plan recipe,
  wgmma_tf32_numerical_conformance params native ->
  wci_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_sound target (wci_mixed_stage params native target component plan recipe).
Proof.
  intros params WgAdmissible Admissible native target component plan recipe Conforming Planned values entries result Caller _
    Result.
  destruct (wci_pipeline_plan_premises _ _ _ _ Planned) as [sites [function [Selected Sites]]].
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct (wci_source_refinement target (pipeline_session _ component) _ sites _ function plan recipe values entries
    Selected Sites Input)
    as [rows [output_view [xview [wview [allocation [final [RowsAt [XAt [WAt [OAt [Execute [Present [Final Shape]]]]]]]]]]]]].
  cbn [wci_mixed_stage mixed_stage_result] in Result.
  destruct Result as [rows' [output_view' [xview' [wview' [allocation' [base [actions [state
    [Views [Present' [Run [_ [Equal Covered]]]]]]]]]]]]].
  destruct (tg_stage_views_unique _ _ _ _ _ _ _ _ _ _ (conj RowsAt (conj XAt (conj WAt OAt))) Views) as [-> [-> [-> ->]]].
  rewrite Present in Present';injection Present' as <-.
  destruct (pipeline_component_source_execution _ _ _ _ _ Caller Execute) as [source [Outcome Source]].
  exists source;split;[exact Outcome|split].
  - exists rows,output_view,xview,wview,allocation,(wc_log state).
    split;[exact (conj RowsAt (conj XAt (conj WAt OAt)))|split;[exact Present|split;[|split;[exact (conj Equal Covered)|]]]].
    + eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact Source|].
      eapply byte_memory_equiv_trans;[apply caller_result_equiv;exact Final|].
      apply tgi_stage_memory_caller_result;exact Present.
    + cbv zeta;intros Pre.
      destruct Run as [[Initial _]|[Rows [Base Runs]]];[subst state;split;intros;contradiction|].
      split.
      * intros idx raw Logged. eapply wc_initial_run_outputs_related_at;[exact Admissible|exact Shape|
          exact (fun i=>tc_load_word_valid _ _ _ _ _)|exact (fun i=>tc_load_word_valid _ _ _ _ _)|exact Conforming|
          eapply wcx_run_guarded_below;[exact (fun i=>tc_load_word_valid _ _ _ _ _)|exact (fun i=>tc_load_word_valid _ _ _ _ _)|exact Pre|exact Runs]|exact Logged].
      * intros idx published Logged. eapply wc_phase_run_refines;[exact Admissible|exact Conforming|exact Shape|
        exact (fun i=>tc_load_word_valid _ _ _ _ _)|exact (fun i=>tc_load_word_valid _ _ _ _ _)|exact Pre|exact Runs|exact Logged].
  - eapply memory_initialized_extension_trans;[apply wp_log_memory_extension;exact Present|].
    apply initialized_extension_equiv,byte_memory_equiv_sym;exact Equal.
Qed.
(** Progress uses an exhausted schedule and the actual output log. *)
Theorem wci_mixed_stage_progress : forall params,wg_profile_admissible params -> tc_profile_admissible params ->
  forall native target component plan recipe,
  wgmma_tf32_numerical_conformance params native -> wgmma_tf32_native_responds native ->
  wci_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_progress target (wci_mixed_stage params native target component plan recipe).
Proof.
  intros params WgAdmissible Admissible native target component plan recipe Conforming Responds Planned values entries Caller Cond.
  destruct (wci_pipeline_plan_premises _ _ _ _ Planned) as [sites [function [Selected Sites]]].
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct (wci_source_refinement target (pipeline_session _ component) _ sites _ function plan recipe values entries
    Selected Sites Input)
    as [rows [output_view [xview [wview [allocation [final [RowsAt [XAt [WAt [OAt [_ [Present _]]]]]]]]]]]].
  set (read:=tc_view_words (source_contract_memory target) (source_subgroup_context target) (listed_memory entries)).
  assert (Valid:forall view,tc_words_valid (read view)) by (intros view i;apply tc_load_word_valid).
  set (c:=(wcep_conv (wcip_ep plan)));set (s:=wcp_shape c);set (g:=wcp_geometry c);set (grid:=wcp_grid c).
  destruct (wci_selected_geometry _ _ _ _ _ _ _ Selected) as [Gate [Geom [G Map]]].
  pose proof (wci_selected_shape _ _ _ _ _ _ _ Selected) as Shape;fold c s in Shape.
  fold c s g grid in Gate,Geom,G. destruct (wc_gate_geometry _ Gate) as [Plane [OC Base]].
  assert (Geometry:wc_geometry_validb g=true) by (rewrite Geom;apply wc_selected_geometry_valid).
  destruct (wc_planar_complete_run native (wcp_guard_free c) s g rows grid (read wview) (read xview)
    Responds (Valid _) (Valid _) Geometry Plane G OC) as [actions [state [Run [Done Complete]]]].
  eexists;exists rows,output_view,xview,wview,allocation,0%Z,actions,state.
  split;[exact (conj RowsAt (conj XAt (conj WAt OAt)))|split;[exact Present|]]. cbv zeta;rewrite <-Shape.
  split.
  - destruct rows as [|n].
    + left;eapply wc_planar_run_empty;eassumption.
    + right;split;[lia|split;[exact Base|exact Run]].
  - split;[exact Done|];split;[apply byte_memory_equiv_refl|apply wci_memory_complete;[exact Map|exact Complete]].
Qed.
(** The stage theorems at the profile of the pre-split composition ([wsp_profile_admissible]), and the
    documented-derived H100 instances. *)
Theorem wci_mixed_stage_sound_split : forall params,wsp_profile_admissible params ->
  forall native target component plan recipe,
  wgmma_tf32_numerical_conformance params native ->
  wci_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_sound target (wci_mixed_stage params native target component plan recipe).
Proof.
  intros params Admissible;destruct (wc_split_profile_admissible params Admissible) as [Wg Tc].
  exact (wci_mixed_stage_sound params Wg Tc).
Qed.
Theorem wci_mixed_stage_progress_split : forall params,wsp_profile_admissible params ->
  forall native target component plan recipe,
  wgmma_tf32_numerical_conformance params native -> wgmma_tf32_native_responds native ->
  wci_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_progress target (wci_mixed_stage params native target component plan recipe).
Proof.
  intros params Admissible;destruct (wc_split_profile_admissible params Admissible) as [Wg Tc].
  exact (wci_mixed_stage_progress params Wg Tc).
Qed.
Theorem wci_mixed_stage_sound_documented : forall native target component plan recipe,
  h100_wgmma_tf32_documented_conformance native ->
  wci_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_sound target (wci_mixed_stage wgmma_tf32_documented_parameters native target component plan recipe).
Proof. exact (wci_mixed_stage_sound_split _ wgmma_documented_split_admissible). Qed.
Theorem wci_mixed_stage_progress_documented : forall native target component plan recipe,
  h100_wgmma_tf32_documented_conformance native -> h100_wgmma_tf32_native_responds native ->
  wci_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_progress target (wci_mixed_stage wgmma_tf32_documented_parameters native target component plan recipe).
Proof. exact (wci_mixed_stage_progress_split _ wgmma_documented_split_admissible). Qed.

(** For each folded publication the channel witnesses come from a single
    half-tile of the coupled guard-free run. *)
From Kcert.Analyses.tf32conv Require Import WgmmaConvFoldRecipe.
From Kcert.Analyses.numerics Require Import WgmmaFoldMachine.
From Kcert.Emit Require Import WgmmaConvFoldPlan.
From Kcert.Numerics.output Require Import WgmmaConvFoldRefinement.

Definition wcm_stage_result native target (plan:wcm_print_plan) (r:wcm_recipe) values entries result : Prop :=
  let s:=wcp_shape (wcmp_conv plan) in let g:=wcp_geometry (wcmp_conv plan) in let grid:=wcp_grid (wcmp_conv plan) in
  let cfg:=source_contract_memory target in let ctx:=source_subgroup_context target in let mem:=listed_memory entries in
  let n:=wcm_groups (wcm_syntax r) in
  exists images ov xv wv bv alloc base actions state,
    wcm_views r values images ov xv wv bv /\ mem (view_allocation ov)=Some alloc /\
    (wc_base_validb s base=true /\
      wcm_fold_run native s g n images (wc_plan s grid base) grid (tc_view_words cfg ctx mem wv)
        (tc_view_words cfg ctx mem xv) (tc_view_words cfg ctx mem bv) (wcm_op_of (config_hardware cfg) (wcm_fold r))
        actions wc_initial state) /\
    wc_schedule_exhausted (wc_tiles s g (images*tg_out_channels s)) grid state /\
    byte_memory_equiv result (wp_log_memory cfg mem ov alloc (wc_log state)) /\
    (forall i,(i<images*(n*tg_out_plane s))%nat -> exists word,In (i,word) (wc_log state)).

Definition wcm_log_related params s n images bias scale w x log :=
  exists raw,forall idx out,In (idx,out) log ->
    wcm_store_words s n images bias scale raw idx out /\
    forall site v,In (site,v) raw -> wc_published_related params s w x (images*tg_out_channels s) site v.

Definition wcm_stage_relation params target (plan:wcm_print_plan) (r:wcm_recipe) values entries source result : Prop :=
  let s:=wcp_shape (wcmp_conv plan) in let cfg:=source_contract_memory target in
  let ctx:=source_subgroup_context target in let mem:=listed_memory entries in let n:=wcm_groups (wcm_syntax r) in
  exists images ov xv wv bv alloc log,wcm_views r values images ov xv wv bv /\ mem (view_allocation ov)=Some alloc /\
    byte_memory_equiv source (tc_stage_memory mem ov alloc (images*(n*tg_out_plane s)) (fun idx=>
      encode_integer (config_byte_order cfg) Store32 (wcm_source_value s n (wcm_fold r) cfg ctx mem xv wv bv idx))) /\
    (byte_memory_equiv result (wp_log_memory cfg mem ov alloc log) /\
     (forall i,(i<images*(n*tg_out_plane s))%nat -> exists word,In (i,word) log)) /\
    let w:=tc_view_words cfg ctx mem wv in let x:=tc_view_words cfg ctx mem xv in
    wc_stage_precondition true s (images*tg_out_channels s) w x ->
    wcm_log_related params s n images (tc_view_words cfg ctx mem bv) (wcm_op_of (config_hardware cfg) (wcm_fold r))
      w x log.

Definition wcm_mixed_stage params native target (component:source_pipeline_component target) plan r : mixed_pipeline_stage target :=
  {|mixed_stage_component:=component;mixed_stage_result:=wcm_stage_result native target plan r;
    mixed_stage_relation:=wcm_stage_relation params target plan r;
    mixed_stage_condition:=fun _ _=>True|}.

Lemma wcm_pipeline_plan_premises target component plan r :
  wcm_pipeline_plan target component=Some (plan,r) ->
  let session:=pipeline_session _ component in let original:=source_api_native_origin target session in
  exists sites f,wcm_native_plan_of (Some original) (tc_pipeline_bits target)
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites f=Some (plan,r) /\
    contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session)
      (stage_source _ _ _ _ _ (pipeline_handle _ component))=Some sites.
Proof.
  intros H session original;unfold wcm_pipeline_plan in H. destruct (wp_pipeline_targetb target);[|discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|] eqn:Sites;[|discriminate].
  destruct (normalized_single_function _) as [f|];[|discriminate].
  exists sites,f;split;assumption || reflexivity.
Qed.

Theorem wcm_mixed_stage_sound : forall params,tc_profile_admissible params -> forall native target component plan r,
  wgmma_tf32_numerical_conformance params native -> wcm_pipeline_plan target component=Some (plan,r) ->
  mixed_stage_sound target (wcm_mixed_stage params native target component plan r).
Proof.
  intros params Profile native target component plan r Device Planned values entries result Caller Cond Result.
  destruct (wcm_pipeline_plan_premises _ _ _ _ Planned) as [sites [f [Selected Sites]]].
  destruct (source_api_tf32_wgmma_conv_fold_refinement_views_at params Profile target (pipeline_session _ component)
    _ sites _ f plan r values entries native Device Selected Sites (pipeline_component_input_check _ _ _ _ Caller))
    as [images [ov [xv [wv [bv [alloc [final [Views [Execute [Present [Bytes Machine]]]]]]]]]]].
  destruct Result as [n [o [x [w [b [a [base [actions [state [V [P [[_ Run] [_ [Result Covered]]]]]]]]]]]]]].
  destruct (wcm_views_unique _ _ _ _ _ _ _ _ _ _ _ _ V Views) as [-> [-> [-> [-> ->]]]].
  rewrite Present in P;injection P as <-.
  destruct (pipeline_component_source_execution _ _ _ _ _ Caller Execute) as [source [Outcome Source]].
  exists source;split;[exact Outcome|split].
  - exists images,ov,xv,wv,bv,alloc,(wc_log state). do 2 (split;[assumption|]). split.
    + eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact Source|].
      eapply byte_memory_equiv_trans;[apply caller_result_equiv;exact Bytes|].
      apply tc_stage_memory_caller_result,Present.
    + split;[exact (conj Result Covered)|]. cbv zeta;intros Pre.
      destruct (Machine base actions state Pre Run) as [raw [Runs Words]]. exists (wc_log raw);exact Words.
  - eapply memory_initialized_extension_trans;[apply wp_log_memory_extension;exact Present|].
    apply initialized_extension_equiv,byte_memory_equiv_sym;exact Result.
Qed.

Theorem wcm_mixed_stage_progress : forall params,tc_profile_admissible params -> forall native target component plan r,
  wgmma_tf32_numerical_conformance params native -> wgmma_tf32_native_responds native -> wcm_pipeline_plan target component=Some (plan,r) ->
  mixed_stage_progress target (wcm_mixed_stage params native target component plan r).
Proof.
  intros params Profile native target component plan r Device Responds Planned values entries Caller Cond.
  destruct (wcm_pipeline_plan_premises _ _ _ _ Planned) as [sites [f [Selected Sites]]].
  destruct (source_api_tf32_wgmma_conv_fold_refinement_views_at params Profile target (pipeline_session _ component)
    _ sites _ f plan r values entries native Device Selected Sites (pipeline_component_input_check _ _ _ _ Caller))
    as [images [ov [xv [wv [bv [alloc [final [Views [_ [Present _]]]]]]]]]].
  set (read:=tc_view_words (source_contract_memory target) (source_subgroup_context target) (listed_memory entries)).
  assert (Valid:forall view,tc_words_valid (read view)) by (intros view i;apply tc_load_word_valid).
  set (c:=wcmp_conv plan);set (s:=wcp_shape c);set (g:=wcp_geometry c);set (grid:=wcp_grid c).
  destruct (wcm_selected_geometry _ _ _ _ _ _ _ Selected) as [L [OC G]].
  fold c s g grid in L,OC,G.
  destruct (wcm_native_plan_sound _ _ _ _ _ _ _ Selected) as [_ [_ [_ [_ [_ [Groups _]]]]]].
  destruct (wcm_complete_run native s g (wcm_groups (wcm_syntax r)) images grid (read wv) (read xv) (read bv)
    (wcm_op_of (config_hardware (source_contract_memory target)) (wcm_fold r)) Responds (Valid _) (Valid _) L G
    ltac:(lia) ltac:(lia)) as [actions [state [Run [Done Complete]]]].
  eexists;exists images,ov,xv,wv,bv,alloc,0%Z,actions,state.
  do 2 (split;[assumption|]). split;[split;[apply wc_printed_zero_base;right;exact OC|exact Run]|].
  split;[exact Done|];split;[apply byte_memory_equiv_refl|exact Complete].
Qed.

Theorem wcm_mixed_stage_sound_split : forall params,wsp_profile_admissible params ->
  forall native target component plan recipe,
  wgmma_tf32_numerical_conformance params native ->
  wcm_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_sound target (wcm_mixed_stage params native target component plan recipe).
Proof.
  intros params Admissible;destruct (wc_split_profile_admissible params Admissible) as [Wg Tc].
  exact (wcm_mixed_stage_sound params Tc).
Qed.
Theorem wcm_mixed_stage_progress_split : forall params,wsp_profile_admissible params ->
  forall native target component plan recipe,
  wgmma_tf32_numerical_conformance params native -> wgmma_tf32_native_responds native ->
  wcm_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_progress target (wcm_mixed_stage params native target component plan recipe).
Proof.
  intros params Admissible;destruct (wc_split_profile_admissible params Admissible) as [Wg Tc].
  exact (wcm_mixed_stage_progress params Tc).
Qed.
Theorem wcm_mixed_stage_sound_documented : forall native target component plan recipe,
  h100_wgmma_tf32_documented_conformance native ->
  wcm_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_sound target (wcm_mixed_stage wgmma_tf32_documented_parameters native target component plan recipe).
Proof. exact (wcm_mixed_stage_sound_split _ wgmma_documented_split_admissible). Qed.
Theorem wcm_mixed_stage_progress_documented : forall native target component plan recipe,
  h100_wgmma_tf32_documented_conformance native -> h100_wgmma_tf32_native_responds native ->
  wcm_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_progress target (wcm_mixed_stage wgmma_tf32_documented_parameters native target component plan recipe).
Proof. exact (wcm_mixed_stage_progress_split _ wgmma_documented_split_admissible). Qed.
(** ** The pre-split [wgmma] GEMM with a general scalar epilogue fused into its accumulator store (#1013)
    (emit/WgmmaPresplitEpiloguePrinter.v, numerics/output/WgmmaPresplitEpilogueRefinement.v).
    The exhausted pre-split run covers every active row and column.
    [wce_log] applies [gpe_recipe_word] at each published index. The same
    underlying log supplies the input to the exact epilogue and the words
    bounded by [wx_output_budget] against [gps_bchain]. *)
Definition wpe_stage_result native target (plan:wpe_print_plan) (recipe:gpe_recipe) values entries result : Prop :=
  let gs:=wpp_shape (wpep_gemm plan) in let grid:=wpp_grid (wpep_gemm plan) in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  let word:=gpe_recipe_word cfg context memory values recipe in
  exists rows kact output_view aview bview allocation base actions state,
  wp_stage_views (gper_gemm recipe) values rows kact output_view aview bview /\
  memory (view_allocation output_view)=Some allocation /\
  let A:=tc_view_words cfg context memory aview in let B:=tc_view_words cfg context memory bview in
  let s:=wpl_shape gs rows kact in let pad:=wgg_pad kact in
  ((state=wg_initial /\ actions=[]) \/ (0<rows)%nat /\
    wpm_brun native (wpl_fast kact) s (wpl_plan s grid base) grid (wps_xa gs A pad) (fun row=>wps_xb gs (gps_b_at gs B row) pad)
      actions wg_initial state) /\
  wp_schedule_exhausted s grid state /\
  byte_memory_equiv result (wp_log_memory cfg memory output_view allocation (wce_log word (wg_log state))) /\
  wg_stage_covered rows (gps_columns gs) (wce_log word (wg_log state)).

Definition wpe_stage_relation params target (plan:wpe_print_plan) (recipe:gpe_recipe) values entries source result : Prop :=
  let gs:=wpp_shape (wpep_gemm plan) in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  let word:=gpe_recipe_word cfg context memory values recipe in
  exists rows kact output_view aview bview allocation (log:list (nat*Z)),
  wp_stage_views (gper_gemm recipe) values rows kact output_view aview bview /\
  memory (view_allocation output_view)=Some allocation /\
  let A:=tc_view_words cfg context memory aview in let B:=tc_view_words cfg context memory bview in
  let s:=wpl_shape gs rows kact in let pad:=wgg_pad kact in
  byte_memory_equiv source (tc_stage_memory memory output_view allocation (rows*gps_columns gs)
    (fun index=>encode_integer (config_byte_order cfg) Store32
      (word index (gps_bchain gs A B kact (index/gps_columns gs) (index mod gps_columns gs))))) /\
  (byte_memory_equiv result (wp_log_memory cfg memory output_view allocation (wce_log word log)) /\
   wg_stage_covered rows (gps_columns gs) (wce_log word log)) /\
  forall index published,In (index,published) log ->
    exists row col,(row<rows)%nat /\ (col<gps_columns gs)%nat /\ index=(row*gps_columns gs+col)%nat /\
      tc_output_related (wx_output_budget params s pad (wx_norm s (wps_xa gs A pad) (wps_xb gs (gps_b_at gs B row) pad) row col))
        (gps_bchain gs A B kact row col) published.

Definition wpe_mixed_stage params native target (component:source_pipeline_component target) plan recipe :
    mixed_pipeline_stage target :=
  {|mixed_stage_component:=component;mixed_stage_result:=wpe_stage_result native target plan recipe;
    mixed_stage_relation:=wpe_stage_relation params target plan recipe;
    mixed_stage_condition:=fun _ _=>True|}.

Lemma wpe_pipeline_plan_premises : forall target component plan recipe,
  wpe_pipeline_plan target component=Some (plan,recipe) ->
  let session:=pipeline_session _ component in let original:=source_api_native_origin target session in
  exists sites function,
  wpe_native_plan_of (Some original) (tc_pipeline_bits target)
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan /\
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session)
    (stage_source _ _ _ _ _ (pipeline_handle _ component))=Some sites /\
  gpe_check_recipe function=Some recipe.
Proof.
  intros target component plan recipe Planned session original;unfold wpe_pipeline_plan in Planned.
  destruct (wp_pipeline_targetb target);[|discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|] eqn:Sites;[|discriminate].
  destruct (normalized_single_function _) as [function|];[|discriminate].
  destruct (wpe_native_plan_of _ _ _ _ _) as [found|] eqn:Selected;[|discriminate].
  destruct (gpe_check_recipe function) as [checked|] eqn:Recipe;[|discriminate].
  injection Planned as <- <-.
  exists sites,function;split;[first [exact Selected|reflexivity]|split;[first [exact Sites|reflexivity]|first [exact Recipe|reflexivity]]].
Qed.

Theorem wpe_mixed_stage_sound : forall params,wsp_profile_admissible params ->
  forall native target component plan recipe,
  wgmma_tf32_numerical_conformance params native ->
  wpe_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_sound target (wpe_mixed_stage params native target component plan recipe).
Proof.
  intros params Admissible native target component plan recipe Conforming Planned values entries result Caller Cond Result.
  destruct (wpe_pipeline_plan_premises _ _ _ _ Planned) as [sites [function [Selected [Sites Recipe]]]].
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct (source_api_presplit_tf32_wgmma_epilogue_refinement_views_at params Admissible target (pipeline_session _ component)
    _ sites _ function plan values entries native Conforming Selected Sites Input recipe Recipe)
    as [rows [kact [output_view [aview [bview [allocation [final
      [RowsAt [CountAt [AAt [BAt [OAt [Execute [Present [Final Machine]]]]]]]]]]]]]]].
  cbn [wpe_mixed_stage mixed_stage_result] in Result.
  destruct Result as [rows' [kact' [output_view' [aview' [bview' [allocation' [base [actions [state
    [Views [Present' [Run [_ [Equal Covered]]]]]]]]]]]]]].
  destruct (wp_stage_views_unique _ _ _ _ _ _ _ _ _ _ _ _ (conj RowsAt (conj CountAt (conj AAt (conj BAt OAt)))) Views)
    as [-> [-> [-> [-> ->]]]].
  rewrite Present in Present';injection Present' as <-.
  destruct (pipeline_component_source_execution _ _ _ _ _ Caller Execute) as [source [Outcome Source]].
  exists source;split;[exact Outcome|split].
  - exists rows,kact,output_view,aview,bview,allocation,(wg_log state).
    split;[exact (conj RowsAt (conj CountAt (conj AAt (conj BAt OAt))))|split;[exact Present|split;[|split;[exact (conj Equal Covered)|]]]].
    + eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact Source|].
      eapply byte_memory_equiv_trans;[apply caller_result_equiv;exact Final|].
      apply tc_stage_memory_caller_result;exact Present.
    + cbv zeta;intros index published Logged.
      destruct Run as [[Initial _]|[Rows Runs]];[subst state;contradiction|].
      destruct (Machine Rows) as [_ [_ [_ Related]]].
      destruct (Related base actions state Runs index published Logged) as [row [col [Row [Col [Index Within]]]]].
      exists row,col;split;[exact Row|split;[exact Col|split;[exact Index|exact Within]]].
  - eapply memory_initialized_extension_trans;[apply wp_log_memory_extension;exact Present|].
    apply initialized_extension_equiv,byte_memory_equiv_sym;exact Equal.
Qed.
(** Progress uses an exhausted schedule and the actual output log. *)
Theorem wpe_mixed_stage_progress : forall params,wsp_profile_admissible params ->
  forall native target component plan recipe,
  wgmma_tf32_numerical_conformance params native -> wgmma_tf32_native_responds native ->
  wpe_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_progress target (wpe_mixed_stage params native target component plan recipe).
Proof.
  intros params Admissible native target component plan recipe Conforming Responds Planned values entries Caller Cond.
  destruct (wpe_pipeline_plan_premises _ _ _ _ Planned) as [sites [function [Selected [Sites Recipe]]]].
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct (source_api_presplit_tf32_wgmma_epilogue_refinement_views_at params Admissible target (pipeline_session _ component)
    _ sites _ function plan values entries native Conforming Selected Sites Input recipe Recipe)
    as [rows [kact [output_view [aview [bview [allocation [final
      [RowsAt [CountAt [AAt [BAt [OAt [_ [Present _]]]]]]]]]]]]]].
  set (read:=tc_view_words (source_contract_memory target) (source_subgroup_context target) (listed_memory entries)).
  assert (Valid:forall view,tc_words_valid (read view)) by (intros view i;apply tc_load_word_valid).
  pose proof (wpe_selected_grid _ _ _ _ _ _ Selected) as G.
  destruct (wp_caller_complete_run native (wpl_fast kact) (wpp_shape (wpep_gemm plan)) rows kact (wpp_grid (wpep_gemm plan))
    (read aview) (read bview) Responds G (Valid _) (Valid _)) as [actions [state [Run [Done Complete]]]].
  eexists;exists rows,kact,output_view,aview,bview,allocation,0%Z,actions,state.
  split;[exact (conj RowsAt (conj CountAt (conj AAt (conj BAt OAt))))|split;[exact Present|]].
  split.
  - destruct rows as [|rows'];[left;eapply wp_run_empty_rows;exact Run|right;split;[lia|exact Run]].
  - split;[exact Done|];split;[apply byte_memory_equiv_refl|apply wce_log_complete;exact Complete].
Qed.
(** The documented-derived H100 instances. *)
Theorem wpe_mixed_stage_sound_documented : forall native target component plan recipe,
  h100_wgmma_tf32_documented_conformance native ->
  wpe_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_sound target (wpe_mixed_stage wgmma_tf32_documented_parameters native target component plan recipe).
Proof. exact (wpe_mixed_stage_sound _ wgmma_documented_split_admissible). Qed.
Theorem wpe_mixed_stage_progress_documented : forall native target component plan recipe,
  h100_wgmma_tf32_documented_conformance native -> h100_wgmma_tf32_native_responds native ->
  wpe_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_progress target (wpe_mixed_stage wgmma_tf32_documented_parameters native target component plan recipe).
Proof. exact (wpe_mixed_stage_progress _ wgmma_documented_split_admissible). Qed.

(** ** The guard-free single-pass TF32 GEMM stage ([contraction.tf32_mma_gemm] under value premises).
    The declared semantics ([tmf_mixed_stage]): a maximal run of the guard-free machine
    (spec/machine/Tf32MmaGemmUnguarded.v) on the stage caller; the published words of its first [rows*N] outputs are
    the stage result. The relation is that of [sg_mixed_stage] with the budget [tm_output_budget] of the single-pass
    chain [gt_chain] (the source word of every output): each published word is the source word or within the budget
    of it. The budget and the run are those of
    [Tf32MmaGemmPremisedRefinement.source_api_tf32_mma_gemm_premised_refinement_views_at]; the device premises are the
    hypotheses of that theorem ([mma_tf32_numerical_conformance], [mma_tf32_native_responds_at]), and the stage's data
    condition is that theorem's: the value premises (finite, below 2^54) and the no-subnormal premises hold on the
    memory the stage reads. The pipeline checker does not check them. *)
Lemma tm_native_finished_maximal : forall native s t A B rows kact grid state,
  (0<grid)%nat -> sg_finished s t rows grid state ->
  forall action next,~tm_step_native native s t A B rows kact grid action state next.
Proof.
  intros native s t A B rows kact grid state Grid Finished action next Step.
  inversion Step as [bid0 state0 value Bid Tile Values];subst;rename action into bid.
  pose proof (Finished bid Bid) as Count.
  set (c:=sg_progress state bid) in *.
  unfold tc_block_tile in Tile.
  assert (Less:(c<sg_block_count s t rows grid bid)%nat).
  { unfold sg_block_count;destruct (Nat.ltb_spec bid (sg_tiles s t rows));[|lia].
    apply (Nat.lt_le_trans _ ((c*grid+grid)/grid));[rewrite (Nat.div_add_l c grid grid) by lia;rewrite Nat.div_same by lia;lia|].
    apply Nat.Div0.div_le_mono;lia. }
  lia.
Qed.

Definition tmf_premises_hold target premises values entries :=
  value_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values premises /\
  normal_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values (premises_normal premises).

Definition tmf_stage_result native target (plan:tm_print_plan) (recipe:gm_recipe) values entries result : Prop :=
  let s:=tmp_shape plan in let grid:=tmp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows kact output_view aview bview allocation actions state,
  sg_stage_views recipe values rows kact output_view aview bview /\
  memory (view_allocation output_view)=Some allocation /\
  let A:=tc_view_words cfg context memory aview in let B:=tc_view_words cfg context memory bview in
  tm_run_native native s (tm_tile_of s) A B rows kact grid actions sg_initial state /\
  (forall action next,~tm_step_native native s (tm_tile_of s) A B rows kact grid action state next) /\
  byte_memory_equiv result (tc_stage_memory memory output_view allocation (rows*gt_columns s)
    (fun idx=>encode_integer (config_byte_order cfg) Store32 (sg_published_word state idx))).

Definition tmf_stage_relation target (plan:tm_print_plan) recipe values entries source result : Prop :=
  let s:=tmp_shape plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows kact output_view aview bview allocation (published:nat->Z),
  sg_stage_views recipe values rows kact output_view aview bview /\
  memory (view_allocation output_view)=Some allocation /\
  let A:=tc_view_words cfg context memory aview in let B:=tc_view_words cfg context memory bview in
  byte_memory_equiv source (tc_stage_memory memory output_view allocation (rows*gt_columns s) (sg_source_payload s cfg A B kact)) /\
  byte_memory_equiv result (tc_stage_memory memory output_view allocation (rows*gt_columns s)
    (fun idx=>encode_integer (config_byte_order cfg) Store32 (published idx))) /\
  forall idx,(idx<rows*gt_columns s)%nat ->
    let r:=(idx/gt_columns s)%nat in let c:=(idx mod gt_columns s)%nat in
    tc_output_related (tm_output_budget s A B kact r c) (gt_chain s A B kact r c) (published idx).

Definition tmf_mixed_stage native target (component:source_pipeline_component target) premises plan recipe : mixed_pipeline_stage target :=
  {|mixed_stage_component:=component;mixed_stage_result:=tmf_stage_result native target plan recipe;
    mixed_stage_relation:=tmf_stage_relation target plan recipe;
    mixed_stage_condition:=tmf_premises_hold target premises|}.

Definition tmf_stage_relation_at params target (plan:tm_print_plan) recipe values entries source result : Prop :=
  let s:=tmp_shape plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows kact output_view aview bview allocation (published:nat->Z),
  sg_stage_views recipe values rows kact output_view aview bview /\
  memory (view_allocation output_view)=Some allocation /\
  let A:=tc_view_words cfg context memory aview in let B:=tc_view_words cfg context memory bview in
  byte_memory_equiv source (tc_stage_memory memory output_view allocation (rows*gt_columns s) (sg_source_payload s cfg A B kact)) /\
  byte_memory_equiv result (tc_stage_memory memory output_view allocation (rows*gt_columns s)
    (fun idx=>encode_integer (config_byte_order cfg) Store32 (published idx))) /\
  forall idx,(idx<rows*gt_columns s)%nat ->
    let r:=(idx/gt_columns s)%nat in let c:=(idx mod gt_columns s)%nat in
    tc_output_related (tm_output_budget_at params s A B kact r c) (gt_chain s A B kact r c) (published idx).
Definition tmf_mixed_stage_at params native target (component:source_pipeline_component target) premises plan recipe :
    mixed_pipeline_stage target :=
  {|mixed_stage_component:=component;mixed_stage_result:=tmf_stage_result native target plan recipe;
    mixed_stage_relation:=tmf_stage_relation_at params target plan recipe;
    mixed_stage_condition:=tmf_premises_hold target premises|}.

Lemma tmf_pipeline_plan_premises : forall target component premises plan recipe,
  tmf_pipeline_plan target component premises=Some (plan,recipe) ->
  let session:=pipeline_session _ component in let original:=source_api_native_origin target session in
  exists sites function,
  tmf_native_plan_of premises (Some original) (tc_pipeline_bits target)
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan /\
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session)
    (stage_source _ _ _ _ _ (pipeline_handle _ component))=Some sites /\
  tm_check_recipe function=Some recipe /\ tm_recipe_unmaskedb recipe=true.
Proof.
  intros target component premises plan recipe Planned session original;unfold tmf_pipeline_plan in Planned.
  destruct (contract_native_bound_plan _ _ _ _) as [sites|] eqn:Sites;[|discriminate].
  destruct (normalized_single_function _) as [function|];[|discriminate].
  destruct (tmf_native_plan_of _ _ _ _ _ _) as [found|] eqn:Selected;[|discriminate].
  destruct (tm_check_recipe function) as [checked|] eqn:Recipe;[|discriminate].
  destruct (tm_recipe_unmaskedb checked) eqn:Unmasked;[|discriminate].
  injection Planned as <- <-.
  exists sites,function;split;[first [exact Selected|reflexivity]|split;[first [exact Sites|reflexivity]|
    split;[first [exact Recipe|reflexivity]|exact Unmasked]]].
Qed.

(** The selected plan has a positive grid. *)
Lemma tmf_plan_grid_positive : forall premises origin bits flags sites function plan,
  tmf_native_plan_of premises origin bits flags sites function=Some plan -> (0<tmp_grid plan)%nat.
Proof.
  intros premises origin bits flags sites function plan Selected.
  unfold tmf_native_plan_of,tmf_native_plan_of_schedule in Selected.
  destruct (tm_premises_dischargeb premises function);[|discriminate].
  pose proof (proj2 (tm_native_plan_limit_requires_recipe_schedule TmDefault _ _ _ _ _ _ _ Selected)) as Facts.
  decompose [and ex] Facts;lia.
Qed.

Theorem tmf_mixed_stage_sound_at : forall params,tmf_profile_admissible params -> forall native target component premises plan recipe,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  tmf_pipeline_plan target component premises=Some (plan,recipe) ->
  mixed_stage_sound target (tmf_mixed_stage_at params native target component premises plan recipe).
Proof.
  intros params Admissible native target component premises plan recipe Conforming Responds Planned values entries result Caller Cond Result.
  destruct (tmf_pipeline_plan_premises _ _ _ _ _ Planned) as [sites [function [Selected [Sites [Recipe Unmasked]]]]].
  (* the plan's shape has the recipe's mask: none for a pipeline stage *)
  assert (Mask:gt_mask (tmp_shape plan)=GtMaskNone).
  { pose proof Selected as Plan;unfold tmf_native_plan_of,tmf_native_plan_of_schedule in Plan.
    destruct (tm_premises_dischargeb premises function);[|discriminate].
    pose proof (proj2 (tm_native_plan_limit_requires_recipe_schedule TmDefault _ _ _ _ _ _ _ Plan)) as Facts.
    destruct Facts as [original' [found [_ [_ [Found [_ [_ [block [grid [ae [be [ce [ru [cu
      [_ [_ [_ [_ [_ [_ [Shape _]]]]]]]]]]]]]]]]]]]]].
    rewrite Recipe in Found;injection Found as <-.
    rewrite Shape;unfold tm_recipe_unmaskedb in Unmasked;cbn [gt_mask tm_recipe_shape].
    destruct (gm_mask_of (gmr_syntax recipe));[reflexivity|discriminate|discriminate]. }
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct Cond as [ValuePremises NormalPremises].
  destruct (source_api_tf32_mma_gemm_premised_refinement_views_at params Admissible target (pipeline_session _ component) _ sites _ function plan
    values entries native premises Conforming Responds Selected Sites Input ValuePremises NormalPremises recipe Recipe)
    as [rows [kact [output_view [aview [bview [allocation [final
      [RowsAt [CountAt [AAt [BAt [OAt [Execute [Present [Final [_ Maximal]]]]]]]]]]]]]]]].
  (* an unmasked stage: the declared word is the chain *)
  unfold gt_output in Final;rewrite Mask in Final.
  cbn [tmf_mixed_stage_at mixed_stage_result] in Result.
  destruct Result as [rows' [kact' [output_view' [aview' [bview' [allocation' [actions [state
    [Views [Present' [Run [Stuck Equal]]]]]]]]]]]].
  destruct (sg_stage_views_unique _ _ _ _ _ _ _ _ _ _ _ _ (conj RowsAt (conj CountAt (conj AAt (conj BAt OAt)))) Views)
    as [-> [-> [-> [-> ->]]]].
  rewrite Present in Present';injection Present' as <-.
  destruct (pipeline_component_source_execution _ _ _ _ _ Caller Execute) as [source [Outcome Source]].
  exists source;split;[exact Outcome|split].
  - exists rows,kact,output_view,aview,bview,allocation,(sg_published_word state).
    split;[exact (conj RowsAt (conj CountAt (conj AAt (conj BAt OAt))))|split;[exact Present|split;[|split;[exact Equal|]]]].
    + eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact Source|].
      eapply byte_memory_equiv_trans;[apply caller_result_equiv;exact Final|].
      apply tc_stage_memory_caller_result;exact Present.
    + intros idx Idx r c.
      destruct (Maximal actions state Run Stuck) as [_ Related].
      destruct (Related idx Idx) as [v [Log Within]].
      unfold gt_output in Within;rewrite Mask in Within.
      unfold sg_published_word;rewrite Log;exact Within.
  - eapply memory_initialized_extension_trans;[apply tc_stage_memory_extension;[exact Present|intros;apply encode_integer_valid]|].
    apply initialized_extension_equiv,byte_memory_equiv_sym;exact Equal.
Qed.
Theorem tmf_mixed_stage_sound : forall native target component premises plan recipe,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  tmf_pipeline_plan target component premises=Some (plan,recipe) ->
  mixed_stage_sound target (tmf_mixed_stage native target component premises plan recipe).
Proof. exact (tmf_mixed_stage_sound_at _ a100_tmf_profile_admissible). Qed.
Theorem tmf_mixed_stage_progress_at : forall params,tmf_profile_admissible params -> forall native target component premises plan recipe,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  tmf_pipeline_plan target component premises=Some (plan,recipe) ->
  mixed_stage_progress target (tmf_mixed_stage_at params native target component premises plan recipe).
Proof.
  intros params Admissible native target component premises plan recipe Conforming Responds Planned values entries Caller Cond.
  destruct (tmf_pipeline_plan_premises _ _ _ _ _ Planned) as [sites [function [Selected [Sites [Recipe _]]]]].
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct Cond as [ValuePremises NormalPremises].
  destruct (source_api_tf32_mma_gemm_premised_refinement_views_at params Admissible target (pipeline_session _ component) _ sites _ function plan
    values entries native premises Conforming Responds Selected Sites Input ValuePremises NormalPremises recipe Recipe)
    as [rows [kact [output_view [aview [bview [allocation [final
      [RowsAt [CountAt [AAt [BAt [OAt [_ [Present [_ [Exists _]]]]]]]]]]]]]]]].
  destruct Exists as [actions [state [Run Finished]]].
  pose proof (tmf_plan_grid_positive _ _ _ _ _ _ _ Selected) as GridPositive.
  eexists;exists rows,kact,output_view,aview,bview,allocation,actions,state.
  split;[exact (conj RowsAt (conj CountAt (conj AAt (conj BAt OAt))))|split;[exact Present|split;[exact Run|split]]].
  - apply tm_native_finished_maximal;[exact GridPositive|exact Finished].
  - apply byte_memory_equiv_refl.
Qed.
Theorem tmf_mixed_stage_progress : forall native target component premises plan recipe,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  tmf_pipeline_plan target component premises=Some (plan,recipe) ->
  mixed_stage_progress target (tmf_mixed_stage native target component premises plan recipe).
Proof. exact (tmf_mixed_stage_progress_at _ a100_tmf_profile_admissible). Qed.

(** ** The guard-free single-pass TF32 GEMM with a scalar epilogue ([contraction.tf32_mma_gemm_epilogue] under value
    premises). The declared semantics ([tmef_mixed_stage]) is that of [tmf_mixed_stage] with the epilogue of the source
    applied at every published index: a maximal run of the guard-free machine on the stage caller; the result writes, at
    each of the first [rows*N] outputs, the source's epilogue ([tmef_word]: the epilogue instructions of the source, its
    loads read from the caller's views) of the machine's published word. The relation is the epilogue of
    [tmf_stage_relation]: the source writes the epilogue of the single-pass chain [gt_chain] and the result the epilogue
    of a word within the budget [tm_output_budget] of it, at every output. The budget and the run are those of
    [Tf32MmaGemmEpiloguePremisedRefinement.source_api_tf32_mma_gemm_epilogue_premised_refinement_views_at]
    ([te_outputs_published_at]); the device premises are the hypotheses of that theorem, and the data condition is its
    value and no-subnormal premises on the memory the stage reads, unchecked by the pipeline checker. *)
Definition tmef_word target (plan:tme_print_plan) env memory : nat->Z->Z :=
  fun index acc=>ge_word (tmep_root plan) (tmep_epilogue plan) (tmep_dot plan) (tmep_row plan) (tmep_column plan)
    (gt_columns (tmp_shape (tmep_gemm plan)))
    (ge_event_load (source_contract_memory target) (source_subgroup_context target) env memory)
    (index/gt_columns (tmp_shape (tmep_gemm plan))) (index mod gt_columns (tmp_shape (tmep_gemm plan))) acc.

(** The epilogue's word does not depend on which parameter environment of the stage values is chosen: the views it
    loads are parameters. *)
Lemma ge_view_positions_parameters : forall parameters views positions,
  ge_view_positions parameters views=Some positions ->
  forall view,In view views -> exists position ty,nth_error parameters position=Some (view,ty).
Proof.
  intros parameters views;induction views as [|v rest IH];intros positions Positions view Member;[contradiction|].
  cbn [ge_view_positions] in Positions.
  destruct (wf_parameter_position parameters v) as [p|] eqn:At;[|discriminate].
  destruct (ge_view_positions parameters rest) as [others|] eqn:Others;[|discriminate].
  destruct Member as [<-|Member].
  - destruct (wf_position_from_sound _ _ _ _ At) as [_ [ty Found]];rewrite Nat.sub_0_r in Found.
    exists p,ty;exact Found.
  - exact (IH _ eq_refl view Member).
Qed.
Lemma tmef_tail_views_parameters : forall function erecipe,
  te_check_recipe function=Some erecipe ->
  forall view,In view (ge_tail_views (ger_epilogue erecipe)) ->
  exists position ty,nth_error (decoded_function_parameters (gmr_decoded (ger_gemm erecipe))) position=Some (view,ty).
Proof.
  intros function erecipe Checked.
  destruct (te_check_recipe_sound _ _ Checked) as [_ Source].
  destruct (te_source_recipe_sound _ _ _ _ _ _ _ _ _ Source)
    as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [Positions _]]]]]]]]]]]].
  exact (ge_view_positions_parameters _ _ _ Positions).
Qed.
Lemma tmef_word_env_free : forall target plan parameters values env env' memory function erecipe,
  te_check_recipe function=Some erecipe ->
  parameters=decoded_function_parameters (gmr_decoded (ger_gemm erecipe)) ->
  tmep_epilogue plan=ger_epilogue erecipe ->
  parameter_environment parameters values env -> parameter_environment parameters values env' ->
  forall index acc,tmef_word target plan env memory index acc=tmef_word target plan env' memory index acc.
Proof.
  intros target plan parameters values env env' memory function erecipe Checked ParameterEq EpilogueIs Env Env' index acc.
  unfold tmef_word;apply ge_word_load_ext.
  intros view n Member;rewrite EpilogueIs in Member.
  destruct (tmef_tail_views_parameters _ _ Checked view Member) as [position [ty At]].
  rewrite <-ParameterEq in At.
  destruct (Env _ _ _ At) as [binding [Value Known]].
  destruct (Env' _ _ _ At) as [binding' [Value' Known']].
  rewrite Value in Value';injection Value' as <-.
  unfold ge_event_load;rewrite Known,Known';reflexivity.
Qed.

Definition tmef_stage_result native target (component:source_pipeline_component target) (plan:tme_print_plan) (recipe:ge_recipe)
    values entries result : Prop :=
  let s:=tmp_shape (tmep_gemm plan) in let grid:=tmp_grid (tmep_gemm plan) in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  let original:=source_api_native_origin target (pipeline_session _ component) in
  exists rows kact output_view aview bview env allocation actions state,
  sg_stage_views (ger_gemm recipe) values rows kact output_view aview bview /\
  parameter_environment (subgroup_origin_parameters original) values env /\
  memory (view_allocation output_view)=Some allocation /\
  let A:=tc_view_words cfg context memory aview in let B:=tc_view_words cfg context memory bview in
  tm_run_native native s tm_print_tile A B rows kact grid actions sg_initial state /\
  (forall action next,~tm_step_native native s tm_print_tile A B rows kact grid action state next) /\
  byte_memory_equiv result (tc_stage_memory memory output_view allocation (rows*gt_columns s)
    (fun idx=>encode_integer (config_byte_order cfg) Store32 (tmef_word target plan env memory idx (sg_published_word state idx)))).

Definition tmef_stage_relation_at params target (component:source_pipeline_component target) (plan:tme_print_plan) (recipe:ge_recipe)
    values entries source result : Prop :=
  let s:=tmp_shape (tmep_gemm plan) in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  let original:=source_api_native_origin target (pipeline_session _ component) in
  exists rows kact output_view aview bview env allocation (published:nat->Z),
  sg_stage_views (ger_gemm recipe) values rows kact output_view aview bview /\
  parameter_environment (subgroup_origin_parameters original) values env /\
  memory (view_allocation output_view)=Some allocation /\
  let A:=tc_view_words cfg context memory aview in let B:=tc_view_words cfg context memory bview in
  byte_memory_equiv source (tc_stage_memory memory output_view allocation (rows*gt_columns s)
    (fun idx=>encode_integer (config_byte_order cfg) Store32
      (tmef_word target plan env memory idx (gt_chain s A B kact (idx/gt_columns s) (idx mod gt_columns s))))) /\
  byte_memory_equiv result (tc_stage_memory memory output_view allocation (rows*gt_columns s)
    (fun idx=>encode_integer (config_byte_order cfg) Store32 (tmef_word target plan env memory idx (published idx)))) /\
  forall idx,(idx<rows*gt_columns s)%nat ->
    let r:=(idx/gt_columns s)%nat in let c:=(idx mod gt_columns s)%nat in
    tc_output_related (tm_output_budget_at params s A B kact r c) (gt_chain s A B kact r c) (published idx).
Definition tmef_stage_relation target := tmef_stage_relation_at a100_mma_tf32_envelope_parameters target.

Definition tmef_mixed_stage native target (component:source_pipeline_component target) premises plan recipe : mixed_pipeline_stage target :=
  {|mixed_stage_component:=component;mixed_stage_result:=tmef_stage_result native target component plan recipe;
    mixed_stage_relation:=tmef_stage_relation target component plan recipe;
    mixed_stage_condition:=tmf_premises_hold target premises|}.
Definition tmef_mixed_stage_at params native target (component:source_pipeline_component target) premises plan recipe :
    mixed_pipeline_stage target :=
  {|mixed_stage_component:=component;mixed_stage_result:=tmef_stage_result native target component plan recipe;
    mixed_stage_relation:=tmef_stage_relation_at params target component plan recipe;
    mixed_stage_condition:=tmf_premises_hold target premises|}.

Lemma tmef_pipeline_plan_premises : forall target component premises plan recipe,
  tmef_pipeline_plan target component premises=Some (plan,recipe) ->
  let session:=pipeline_session _ component in let original:=source_api_native_origin target session in
  exists sites function,
  tmef_native_plan_of premises (Some original) (tc_pipeline_bits target)
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan /\
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session)
    (stage_source _ _ _ _ _ (pipeline_handle _ component))=Some sites /\
  te_check_recipe function=Some recipe.
Proof.
  intros target component premises plan recipe Planned session original;unfold tmef_pipeline_plan in Planned.
  destruct (contract_native_bound_plan _ _ _ _) as [sites|] eqn:Sites;[|discriminate].
  destruct (normalized_single_function _) as [function|];[|discriminate].
  destruct (tmef_native_plan_of _ _ _ _ _ _) as [found|] eqn:Selected;[|discriminate].
  destruct (te_check_recipe function) as [checked|] eqn:Recipe;[|discriminate].
  injection Planned as <- <-.
  exists sites,function;split;[first [exact Selected|reflexivity]|split;[first [exact Sites|reflexivity]|first [exact Recipe|reflexivity]]].
Qed.

(** The selected plan has a positive grid. *)
Lemma tmef_plan_grid_positive : forall premises origin bits flags sites function plan,
  tmef_native_plan_of premises origin bits flags sites function=Some plan -> (0<tmp_grid (tmep_gemm plan))%nat.
Proof.
  intros premises origin bits flags sites function plan Selected.
  unfold tmef_native_plan_of,tmef_native_plan_of_schedule in Selected.
  destruct (tme_premises_dischargeb premises function);[|discriminate].
  pose proof (proj2 (tme_native_plan_limit_requires_recipe_schedule TmDefault _ _ _ _ _ _ _ Selected)) as Facts.
  decompose [and ex] Facts;lia.
Qed.

Lemma tmef_plan_facts : forall premises original bits flags sites function plan recipe,
  tmef_native_plan_of premises (Some original) bits flags sites function=Some plan ->
  te_check_recipe function=Some recipe ->
  subgroup_origin_parameters original=decoded_function_parameters (gmr_decoded (ger_gemm recipe)) /\
  tmep_epilogue plan=ger_epilogue recipe.
Proof.
  intros premises original bits flags sites function plan recipe Selected Recipe.
  unfold tmef_native_plan_of,tmef_native_plan_of_schedule in Selected.
  destruct (tme_premises_dischargeb premises function);[|discriminate].
  destruct (proj2 (tme_native_plan_limit_requires_recipe_schedule TmDefault _ _ _ _ _ _ _ Selected))
    as [actual [erecipe [Origin [_ [Recipe0 [Matches [_ [EpilogueIs _]]]]]]]].
  injection Origin as <-.
  assert (Same:recipe=erecipe) by congruence;subst erecipe.
  split;[|exact EpilogueIs].
  unfold gm_origin_matchesb in Matches.
  destruct (subgroup_origin_index original) eqn:Index;[discriminate|].
  apply Bool.andb_true_iff in Matches as [SameParameters _].
  apply (list_equalb_spec _ _ subgroup_origin_parameter_eqb_spec) in SameParameters.
  exact SameParameters.
Qed.

Theorem tmef_mixed_stage_sound_at : forall params,tmf_profile_admissible params -> forall native target component premises plan recipe,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  tmef_pipeline_plan target component premises=Some (plan,recipe) ->
  mixed_stage_sound target (tmef_mixed_stage_at params native target component premises plan recipe).
Proof.
  intros params Admissible native target component premises plan recipe Conforming Responds Planned values entries result Caller Cond Result.
  destruct (tmef_pipeline_plan_premises _ _ _ _ _ Planned) as [sites [function [Selected [Sites Recipe]]]].
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct Cond as [ValuePremises NormalPremises].
  destruct (source_api_tf32_mma_gemm_epilogue_premised_refinement_views_at params Admissible target (pipeline_session _ component)
    _ sites _ function plan values entries native premises Conforming Responds Selected Sites Input ValuePremises NormalPremises recipe Recipe)
    as [rows [kact [output_view [aview [bview [env [allocation [final
      [Environment [RowsAt [CountAt [AAt [BAt [OAt [Execute [Present [Final [_ Maximal]]]]]]]]]]]]]]]]]].
  cbn [tmef_mixed_stage_at mixed_stage_result] in Result.
  destruct Result as [rows' [kact' [output_view' [aview' [bview' [env' [allocation' [actions [state
    [Views [Environment' [Present' [Run [Stuck Equal]]]]]]]]]]]]]].
  destruct (sg_stage_views_unique _ _ _ _ _ _ _ _ _ _ _ _ (conj RowsAt (conj CountAt (conj AAt (conj BAt OAt)))) Views)
    as [-> [-> [-> [-> ->]]]].
  rewrite Present in Present';injection Present' as <-.
  destruct (tmef_plan_facts _ _ _ _ _ _ _ _ Selected Recipe) as [ParameterEq EpilogueIs].
  assert (WordSame:forall idx acc,tmef_word target plan env' (listed_memory entries) idx acc=tmef_word target plan env (listed_memory entries) idx acc).
  { intros idx acc;eapply tmef_word_env_free;[exact Recipe|exact ParameterEq|exact EpilogueIs|exact Environment'|exact Environment]. }
  destruct (pipeline_component_source_execution _ _ _ _ _ Caller Execute) as [source [Outcome Source]].
  exists source;split;[exact Outcome|split].
  - exists rows,kact,output_view,aview,bview,env,allocation,(sg_published_word state).
    split;[exact (conj RowsAt (conj CountAt (conj AAt (conj BAt OAt))))|split;[exact Environment|split;[exact Present|split;[|split]]]].
    + eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact Source|].
      eapply byte_memory_equiv_trans;[apply caller_result_equiv;exact Final|].
      apply tc_stage_memory_caller_result;exact Present.
    + replace (fun idx=>encode_integer (config_byte_order (source_contract_memory target)) Store32
        (tmef_word target plan env (listed_memory entries) idx (sg_published_word state idx)))
        with (fun idx=>encode_integer (config_byte_order (source_contract_memory target)) Store32
        (tmef_word target plan env' (listed_memory entries) idx (sg_published_word state idx)))
        by (apply functional_extensionality;intros idx;rewrite WordSame;reflexivity).
      exact Equal.
    + intros idx Idx r c.
      destruct (Maximal actions state Run Stuck) as [_ Related].
      destruct (Related idx Idx) as [v [Log [Within _]]].
      unfold sg_published_word;rewrite Log;exact Within.
  - eapply memory_initialized_extension_trans;[apply tc_stage_memory_extension;[exact Present|intros;apply encode_integer_valid]|].
    apply initialized_extension_equiv,byte_memory_equiv_sym;exact Equal.
Qed.
Theorem tmef_mixed_stage_sound : forall native target component premises plan recipe,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  tmef_pipeline_plan target component premises=Some (plan,recipe) ->
  mixed_stage_sound target (tmef_mixed_stage native target component premises plan recipe).
Proof. exact (tmef_mixed_stage_sound_at _ a100_tmf_profile_admissible). Qed.
Theorem tmef_mixed_stage_progress_at : forall params,tmf_profile_admissible params -> forall native target component premises plan recipe,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  tmef_pipeline_plan target component premises=Some (plan,recipe) ->
  mixed_stage_progress target (tmef_mixed_stage_at params native target component premises plan recipe).
Proof.
  intros params Admissible native target component premises plan recipe Conforming Responds Planned values entries Caller Cond.
  destruct (tmef_pipeline_plan_premises _ _ _ _ _ Planned) as [sites [function [Selected [Sites Recipe]]]].
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct Cond as [ValuePremises NormalPremises].
  destruct (source_api_tf32_mma_gemm_epilogue_premised_refinement_views_at params Admissible target (pipeline_session _ component)
    _ sites _ function plan values entries native premises Conforming Responds Selected Sites Input ValuePremises NormalPremises recipe Recipe)
    as [rows [kact [output_view [aview [bview [env [allocation [final
      [Environment [RowsAt [CountAt [AAt [BAt [OAt [_ [Present [_ [Exists _]]]]]]]]]]]]]]]]]].
  destruct Exists as [actions [state [Run Finished]]].
  pose proof (tmef_plan_grid_positive _ _ _ _ _ _ _ Selected) as GridPositive.
  eexists;exists rows,kact,output_view,aview,bview,env,allocation,actions,state.
  split;[exact (conj RowsAt (conj CountAt (conj AAt (conj BAt OAt))))|split;[exact Environment|split;[exact Present|split;[exact Run|split]]]].
  - apply tm_native_finished_maximal;[exact GridPositive|exact Finished].
  - apply byte_memory_equiv_refl.
Qed.
Theorem tmef_mixed_stage_progress : forall native target component premises plan recipe,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  tmef_pipeline_plan target component premises=Some (plan,recipe) ->
  mixed_stage_progress target (tmef_mixed_stage native target component premises plan recipe).
Proof. exact (tmef_mixed_stage_progress_at _ a100_tmf_profile_admissible). Qed.

(** ** The guard-free single-pass TF32 GEMM epilogue with GroupNorm moment partials (#1343,
    [contraction.tf32_mma_gemm_epilogue [grid, W]] under value premises, [PipelineTf32PartialsPolicy]). The stage has two
    outputs. The declared semantics ([tmp_mixed_stage]) at C is that of [tmef_mixed_stage]: a maximal run of the
    guard-free machine on the stage caller, and at each of the first [rows*N] outputs the source's epilogue of the
    machine's published word. At P it writes, at every word [j < tgp_partials_extent W N rows], the partials word
    [tgp_partials_word W N cw j] (spec/machine/Tf32MmaGemmPartials.v) over the words [cw] of C in the memory after the
    C store. The relation is that of [tmef_stage_relation] at C, each side's P over its own C words. The budget, the
    run and the P words are those of
    [Tf32MmaGemmPartialsRefinement.source_api_tf32_mma_gemm_partials_refinement_views_at]; the device premises are the
    hypotheses of that theorem, and the data condition is its value and no-subnormal premises on the memory the stage
    reads, unchecked by the pipeline checker. *)
Definition tmp_stage_views (recipe:tmp_recipe) values rows kact output_view aview bview pview :=
  nth_error values (gpos_rows (tmpr_positions recipe))=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  nth_error values (gpos_count (tmpr_positions recipe))=Some (ScalarBinding (Bits Index (Z.of_nat kact))) /\
  argument_view values (gpos_a (tmpr_positions recipe))=Some aview /\
  argument_view values (gpos_b (tmpr_positions recipe))=Some bview /\
  argument_view values (gpos_c (tmpr_positions recipe))=Some output_view /\
  argument_view values (tmpr_partials_position recipe)=Some pview.
Lemma tmp_stage_views_unique : forall recipe values rows kact output_view aview bview pview
    rows' kact' output_view' aview' bview' pview',
  tmp_stage_views recipe values rows kact output_view aview bview pview ->
  tmp_stage_views recipe values rows' kact' output_view' aview' bview' pview' ->
  rows'=rows /\ kact'=kact /\ output_view'=output_view /\ aview'=aview /\ bview'=bview /\ pview'=pview.
Proof.
  intros recipe values rows kact output_view aview bview pview rows' kact' output_view' aview' bview' pview'
    [R [K [Av [Bv [O P]]]]] [R' [K' [Av' [Bv' [O' P']]]]].
  rewrite R in R';rewrite K in K';rewrite Av in Av';rewrite Bv in Bv';rewrite O in O';rewrite P in P'.
  injection R' as R';injection K' as K';injection Av' as Av';injection Bv' as Bv';injection O' as O';injection P' as P'.
  repeat split;[lia|lia|congruence|congruence|congruence|congruence].
Qed.

(** The memory after the P store: P's first [tgp_partials_extent W N rows] words are the partials words over the C
    words of [cmemory]. *)
Definition tmp_partials_memory target (plan:tmp_print_plan) cmemory output_view pview pallocation rows :=
  let cfg:=source_contract_memory target in let N:=gt_columns (tmp_shape (tmep_gemm (tmpp_epilogue plan))) in
  tc_stage_memory cmemory pview pallocation (tgp_partials_extent (tmpp_width plan) N rows)
    (fun j=>encode_integer (config_byte_order cfg) Store32
      (tgp_partials_word (tmpp_width plan) N (tc_view_words cfg (source_subgroup_context target) cmemory output_view) j)).

Definition tmp_stage_result native target (component:source_pipeline_component target) (plan:tmp_print_plan)
    (recipe:tmp_recipe) values entries result : Prop :=
  let eplan:=tmpp_epilogue plan in
  let s:=tmp_shape (tmep_gemm eplan) in let grid:=tmp_grid (tmep_gemm eplan) in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  let original:=source_api_native_origin target (pipeline_session _ component) in
  exists rows kact output_view aview bview pview env allocation pallocation actions state,
  tmp_stage_views recipe values rows kact output_view aview bview pview /\
  parameter_environment (subgroup_origin_parameters original) values env /\
  memory (view_allocation output_view)=Some allocation /\ memory (view_allocation pview)=Some pallocation /\
  view_allocation pview<>view_allocation output_view /\
  let A:=tc_view_words cfg context memory aview in let B:=tc_view_words cfg context memory bview in
  tm_run_native native s tm_print_tile A B rows kact grid actions sg_initial state /\
  (forall action next,~tm_step_native native s tm_print_tile A B rows kact grid action state next) /\
  byte_memory_equiv result (tmp_partials_memory target plan
    (tc_stage_memory memory output_view allocation (rows*gt_columns s)
      (fun idx=>encode_integer (config_byte_order cfg) Store32 (tmef_word target eplan env memory idx (sg_published_word state idx))))
    output_view pview pallocation rows).

Definition tmp_stage_relation_at params target (component:source_pipeline_component target) (plan:tmp_print_plan)
    (recipe:tmp_recipe) values entries source result : Prop :=
  let eplan:=tmpp_epilogue plan in
  let s:=tmp_shape (tmep_gemm eplan) in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  let original:=source_api_native_origin target (pipeline_session _ component) in
  exists rows kact output_view aview bview pview env allocation pallocation (published:nat->Z),
  tmp_stage_views recipe values rows kact output_view aview bview pview /\
  parameter_environment (subgroup_origin_parameters original) values env /\
  memory (view_allocation output_view)=Some allocation /\ memory (view_allocation pview)=Some pallocation /\
  view_allocation pview<>view_allocation output_view /\
  let A:=tc_view_words cfg context memory aview in let B:=tc_view_words cfg context memory bview in
  byte_memory_equiv source (tmp_partials_memory target plan
    (tc_stage_memory memory output_view allocation (rows*gt_columns s)
      (fun idx=>encode_integer (config_byte_order cfg) Store32
        (tmef_word target eplan env memory idx (gt_chain s A B kact (idx/gt_columns s) (idx mod gt_columns s)))))
    output_view pview pallocation rows) /\
  byte_memory_equiv result (tmp_partials_memory target plan
    (tc_stage_memory memory output_view allocation (rows*gt_columns s)
      (fun idx=>encode_integer (config_byte_order cfg) Store32 (tmef_word target eplan env memory idx (published idx))))
    output_view pview pallocation rows) /\
  forall idx,(idx<rows*gt_columns s)%nat ->
    let r:=(idx/gt_columns s)%nat in let c:=(idx mod gt_columns s)%nat in
    tc_output_related (tm_output_budget_at params s A B kact r c) (gt_chain s A B kact r c) (published idx).
Definition tmp_stage_relation target := tmp_stage_relation_at a100_mma_tf32_envelope_parameters target.

Definition tmp_mixed_stage native target (component:source_pipeline_component target) premises plan recipe : mixed_pipeline_stage target :=
  {|mixed_stage_component:=component;mixed_stage_result:=tmp_stage_result native target component plan recipe;
    mixed_stage_relation:=tmp_stage_relation target component plan recipe;
    mixed_stage_condition:=tmf_premises_hold target premises|}.
Definition tmp_mixed_stage_at params native target (component:source_pipeline_component target) premises plan recipe :
    mixed_pipeline_stage target :=
  {|mixed_stage_component:=component;mixed_stage_result:=tmp_stage_result native target component plan recipe;
    mixed_stage_relation:=tmp_stage_relation_at params target component plan recipe;
    mixed_stage_condition:=tmf_premises_hold target premises|}.

Lemma tmp_pipeline_plan_premises : forall target component premises grid plan recipe,
  tmp_pipeline_plan target component premises grid=Some (plan,recipe) ->
  let session:=pipeline_session _ component in let original:=source_api_native_origin target session in
  exists sites function W,
  tmp_native_plan_of premises (Some original) (tc_pipeline_bits target)
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites grid W function=Some plan /\
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session)
    (stage_source _ _ _ _ _ (pipeline_handle _ component))=Some sites /\
  tmp_check_recipe W function=Some recipe.
Proof.
  intros target component premises grid plan recipe Planned session original;unfold tmp_pipeline_plan in Planned.
  destruct (contract_native_bound_plan _ _ _ _) as [sites|] eqn:Sites;[|discriminate].
  destruct (normalized_single_function _) as [function|];[|discriminate].
  destruct (tmp_pipeline_width function) as [W|];[|discriminate].
  destruct (tmp_native_plan_of _ _ _ _ _ _ _ _) as [found|] eqn:Selected;[|discriminate].
  destruct (tmp_check_recipe W function) as [checked|] eqn:Recipe;[|discriminate].
  injection Planned as <- <-.
  exists sites,function,W;split;[first [exact Selected|reflexivity]|split;[first [exact Sites|reflexivity]|first [exact Recipe|reflexivity]]].
Qed.

(** The plan's facts the stage needs: the source's parameters, its epilogue, the width and a positive grid. *)
Lemma tmp_plan_stage_facts : forall premises original bits flags sites grid W function plan recipe,
  tmp_native_plan_of premises (Some original) bits flags sites grid W function=Some plan ->
  tmp_check_recipe W function=Some recipe ->
  subgroup_origin_parameters original=decoded_function_parameters (tmpr_decoded recipe) /\
  tmep_epilogue (tmpp_epilogue plan)=tmpr_epilogue recipe /\ tmpp_width plan=W /\
  (0<tmp_grid (tmep_gemm (tmpp_epilogue plan)))%nat.
Proof.
  intros premises original bits flags sites grid W function plan recipe Selected Recipe.
  destruct (tmp_native_plan_facts _ _ _ _ _ _ _ _ _ Selected)
    as [actual [r [Origin [_ [Recipe0 [Matches [_ [_ [_ [_ [WidthIs [_ [_ [EpilogueIs Rest]]]]]]]]]]]]]].
  injection Origin as <-.
  assert (Same:recipe=r) by congruence;subst r.
  decompose [and ex] Rest.
  split;[|split;[exact EpilogueIs|split;[exact WidthIs|lia]]].
  unfold tmp_origin_matchesb in Matches.
  destruct (subgroup_origin_index original);[discriminate|].
  apply Bool.andb_true_iff in Matches as [SameParameters _].
  apply (list_equalb_spec _ _ subgroup_origin_parameter_eqb_spec) in SameParameters.
  exact SameParameters.
Qed.

(** The epilogue's word of the partials stage does not depend on which parameter environment of the stage values is
    chosen: the views it loads are parameters. *)
Lemma tmp_word_env_free : forall target plan parameters values env env' memory W function recipe,
  tmp_check_recipe W function=Some recipe ->
  parameters=decoded_function_parameters (tmpr_decoded recipe) ->
  tmep_epilogue plan=tmpr_epilogue recipe ->
  parameter_environment parameters values env -> parameter_environment parameters values env' ->
  forall index acc,tmef_word target plan env memory index acc=tmef_word target plan env' memory index acc.
Proof.
  intros target plan parameters values env env' memory W function recipe Checked ParameterEq EpilogueIs Env Env' index acc.
  destruct (tmp_check_recipe_sound _ _ _ Checked) as [_ [_ Source]].
  destruct (tmp_source_recipe_sound _ _ _ _ _ _ _ Source) as [gemm [_ [GemmRecipe _]]].
  destruct (te_source_recipe_sound _ _ _ _ _ _ _ _ _ GemmRecipe)
    as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [Positions _]]]]]]]]]]]].
  unfold tmef_word;apply ge_word_load_ext.
  intros view n Member;rewrite EpilogueIs in Member.
  destruct (ge_view_positions_parameters _ _ _ Positions view Member) as [position [ty At]].
  rewrite <-ParameterEq in At.
  destruct (Env _ _ _ At) as [binding [Value Known]].
  destruct (Env' _ _ _ At) as [binding' [Value' Known']].
  rewrite Value in Value';injection Value' as <-.
  unfold ge_event_load;rewrite Known,Known';reflexivity.
Qed.

(** The two stores keep the caller's allocations: the caller's result of the P store over the C store is that memory. *)
Lemma tmp_stage_memory_caller_result : forall values entries output_view allocation count payload pview pallocation pcount ppayload,
  listed_memory entries (view_allocation output_view)=Some allocation ->
  listed_memory entries (view_allocation pview)=Some pallocation ->
  let cmemory:=tc_stage_memory (listed_memory entries) output_view allocation count payload in
  byte_memory_equiv (caller_result (serial_input values entries) (tc_stage_memory cmemory pview pallocation pcount ppayload))
    (tc_stage_memory cmemory pview pallocation pcount ppayload).
Proof.
  intros values entries output_view allocation count payload pview pallocation pcount ppayload Present PPresent cmemory id.
  unfold caller_result;cbn [serial_input input_caller].
  destruct (existsb (fun entry=>Nat.eqb id (entry_identity entry)) entries) eqn:Listed.
  - destruct (tc_stage_memory cmemory _ _ _ _ id);[apply allocation_equiv_refl|exact I].
  - assert (Absent:forall other,listed_memory entries id=Some other -> False).
    { intros other Lookup.
      destruct (lookup_allocation_entry _ _ _ Lookup) as [entry [Member [Identity _]]].
      assert (existsb (fun entry=>Nat.eqb id (entry_identity entry)) entries=true)
        by (apply existsb_exists;exists entry;split;[exact Member|apply Nat.eqb_eq;symmetry;exact Identity]).
      congruence. }
    unfold cmemory,tc_stage_memory,subgroup_output_memory,replace_allocation.
    destruct (Nat.eqb id (view_allocation pview)) eqn:SameP.
    + apply Nat.eqb_eq in SameP;subst id;exfalso;exact (Absent _ PPresent).
    + destruct (Nat.eqb id (view_allocation output_view)) eqn:Same.
      * apply Nat.eqb_eq in Same;subst id;exfalso;exact (Absent _ Present).
      * destruct (listed_memory entries id) as [other|] eqn:Lookup;[exfalso;exact (Absent _ eq_refl)|exact I].
Qed.

(** The two stores are an initialized extension of the caller memory. *)
Lemma tmp_stage_memory_extension : forall memory output_view allocation count payload pview pallocation pcount ppayload,
  memory (view_allocation output_view)=Some allocation -> memory (view_allocation pview)=Some pallocation ->
  view_allocation pview<>view_allocation output_view ->
  (forall output,Forall byte_valid (payload output)) -> (forall output,Forall byte_valid (ppayload output)) ->
  memory_initialized_extension memory
    (tc_stage_memory (tc_stage_memory memory output_view allocation count payload) pview pallocation pcount ppayload).
Proof.
  intros memory output_view allocation count payload pview pallocation pcount ppayload Present PPresent Apart Valid PValid.
  eapply memory_initialized_extension_trans;[apply tc_stage_memory_extension;[exact Present|exact Valid]|].
  apply tc_stage_memory_extension;[|exact PValid].
  unfold tc_stage_memory,subgroup_output_memory;rewrite replace_allocation_other by exact Apart;exact PPresent.
Qed.

Theorem tmp_mixed_stage_sound_at : forall params,tmf_profile_admissible params -> forall native target component premises grid
    plan recipe,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  tmp_pipeline_plan target component premises grid=Some (plan,recipe) ->
  mixed_stage_sound target (tmp_mixed_stage_at params native target component premises plan recipe).
Proof.
  intros params Admissible native target component premises grid plan recipe Conforming Responds Planned values entries result
    Caller Cond Result.
  destruct (tmp_pipeline_plan_premises _ _ _ _ _ _ Planned) as [sites [function [W [Selected [Sites Recipe]]]]].
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct Cond as [ValuePremises NormalPremises].
  destruct (source_api_tf32_mma_gemm_partials_refinement_views_at params Admissible target (pipeline_session _ component)
    _ sites _ function plan values entries native premises grid W Conforming Responds Selected Sites Input ValuePremises
    NormalPremises recipe Recipe)
    as [rows [kact [output_view [aview [bview [pview [env [allocation [pallocation [final
      [Environment [RowsAt [CountAt [AAt [BAt [OAt [PAt [Apart [Execute [Present [PPresent [Final [_ Maximal]]]]]]]]]]]]]]]]]]]]]]].
  cbn [tmp_mixed_stage_at mixed_stage_result] in Result.
  destruct Result as [rows' [kact' [output_view' [aview' [bview' [pview' [env' [allocation' [pallocation' [actions [state
    [Views [Environment' [Present' [PPresent' [_ [Run [Stuck Equal]]]]]]]]]]]]]]]]]].
  destruct (tmp_stage_views_unique _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (conj RowsAt (conj CountAt (conj AAt (conj BAt (conj OAt PAt))))) Views) as [-> [-> [-> [-> [-> ->]]]]].
  rewrite Present in Present';injection Present' as <-.
  rewrite PPresent in PPresent';injection PPresent' as <-.
  destruct (tmp_plan_stage_facts _ _ _ _ _ _ _ _ _ _ Selected Recipe) as [ParameterEq [EpilogueIs [WidthIs _]]].
  assert (WordSame:forall idx acc,tmef_word target (tmpp_epilogue plan) env' (listed_memory entries) idx acc=
    tmef_word target (tmpp_epilogue plan) env (listed_memory entries) idx acc).
  { intros idx acc;eapply tmp_word_env_free;
      [exact Recipe|exact ParameterEq|exact EpilogueIs|exact Environment'|exact Environment]. }
  subst W.
  destruct (pipeline_component_source_execution _ _ _ _ _ Caller Execute) as [source [Outcome Source]].
  exists source;split;[exact Outcome|split].
  - exists rows,kact,output_view,aview,bview,pview,env,allocation,pallocation,(sg_published_word state).
    split;[exact (conj RowsAt (conj CountAt (conj AAt (conj BAt (conj OAt PAt)))))|].
    split;[exact Environment|split;[exact Present|split;[exact PPresent|split;[exact Apart|split;[|split]]]]].
    + eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact Source|].
      eapply byte_memory_equiv_trans;[apply caller_result_equiv;exact Final|].
      apply (tmp_stage_memory_caller_result values entries output_view allocation _ _ pview pallocation _ _ Present PPresent).
    + replace (fun idx=>encode_integer (config_byte_order (source_contract_memory target)) Store32
        (tmef_word target (tmpp_epilogue plan) env (listed_memory entries) idx (sg_published_word state idx)))
        with (fun idx=>encode_integer (config_byte_order (source_contract_memory target)) Store32
        (tmef_word target (tmpp_epilogue plan) env' (listed_memory entries) idx (sg_published_word state idx)))
        by (apply functional_extensionality;intros idx;rewrite WordSame;reflexivity).
      exact Equal.
    + intros idx Idx r c.
      destruct (Maximal actions state Run Stuck) as [_ Related].
      destruct (Related idx Idx) as [v [Log [Within _]]].
      unfold sg_published_word;rewrite Log;exact Within.
  - eapply memory_initialized_extension_trans;
      [apply tmp_stage_memory_extension;[exact Present|exact PPresent|exact Apart|intros;apply encode_integer_valid|
        intros;apply encode_integer_valid]|].
    apply initialized_extension_equiv,byte_memory_equiv_sym;exact Equal.
Qed.
Theorem tmp_mixed_stage_sound : forall native target component premises grid plan recipe,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  tmp_pipeline_plan target component premises grid=Some (plan,recipe) ->
  mixed_stage_sound target (tmp_mixed_stage native target component premises plan recipe).
Proof. exact (tmp_mixed_stage_sound_at _ a100_tmf_profile_admissible). Qed.
Theorem tmp_mixed_stage_progress_at : forall params,tmf_profile_admissible params -> forall native target component premises grid
    plan recipe,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  tmp_pipeline_plan target component premises grid=Some (plan,recipe) ->
  mixed_stage_progress target (tmp_mixed_stage_at params native target component premises plan recipe).
Proof.
  intros params Admissible native target component premises grid plan recipe Conforming Responds Planned values entries Caller Cond.
  destruct (tmp_pipeline_plan_premises _ _ _ _ _ _ Planned) as [sites [function [W [Selected [Sites Recipe]]]]].
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct Cond as [ValuePremises NormalPremises].
  destruct (source_api_tf32_mma_gemm_partials_refinement_views_at params Admissible target (pipeline_session _ component)
    _ sites _ function plan values entries native premises grid W Conforming Responds Selected Sites Input ValuePremises
    NormalPremises recipe Recipe)
    as [rows [kact [output_view [aview [bview [pview [env [allocation [pallocation [final
      [Environment [RowsAt [CountAt [AAt [BAt [OAt [PAt [Apart [_ [Present [PPresent [_ [Exists _]]]]]]]]]]]]]]]]]]]]]]].
  destruct Exists as [actions [state [Run Finished]]].
  destruct (tmp_plan_stage_facts _ _ _ _ _ _ _ _ _ _ Selected Recipe) as [_ [_ [_ GridPositive]]].
  eexists;exists rows,kact,output_view,aview,bview,pview,env,allocation,pallocation,actions,state.
  split;[exact (conj RowsAt (conj CountAt (conj AAt (conj BAt (conj OAt PAt)))))|].
  split;[exact Environment|split;[exact Present|split;[exact PPresent|split;[exact Apart|split;[exact Run|split]]]]].
  - apply tm_native_finished_maximal;[exact GridPositive|exact Finished].
  - apply byte_memory_equiv_refl.
Qed.
Theorem tmp_mixed_stage_progress : forall native target component premises grid plan recipe,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  tmp_pipeline_plan target component premises grid=Some (plan,recipe) ->
  mixed_stage_progress target (tmp_mixed_stage native target component premises plan recipe).
Proof. exact (tmp_mixed_stage_progress_at _ a100_tmf_profile_admissible). Qed.

(** ** The declared stage of a checked mixed component. *)
Definition mixed_pipeline_stage_of native target (component:source_mixed_pipeline_component target) : mixed_pipeline_stage target :=
  match mixed_pipeline_policy component with
  | PipelineExactPolicy=>exact_mixed_stage target (mixed_pipeline_component component)
  | PipelineTf32Policy _=>match tc_pipeline_plan target (mixed_pipeline_component component) with
    | Some (plan,recipe)=>tc_mixed_stage native target (mixed_pipeline_component component) plan recipe
    | None=>match sg_pipeline_plan target (mixed_pipeline_component component) with
      | Some (plan,recipe)=>sg_mixed_stage native target (mixed_pipeline_component component) plan recipe
      | None=>match tg_pipeline_plan target (mixed_pipeline_component component) with
        | Some (plan,recipe)=>tg_mixed_stage native target (mixed_pipeline_component component) plan recipe
        | None=>match tq_pipeline_plan target (mixed_pipeline_component component) with
          | Some (plan,recipe)=>tq_mixed_stage native target (mixed_pipeline_component component) plan recipe
          | None=>match tqe_pipeline_plan target (mixed_pipeline_component component) with
            | Some (plan,recipe)=>tqe_mixed_stage native target (mixed_pipeline_component component) plan recipe
            | None=>exact_mixed_stage target (mixed_pipeline_component component) end end end end end
  | PipelineTf32PremisedPolicy _ premises=>if t3_pipeline_requestedb target (mixed_pipeline_component component) then
    match t3_pipeline_plan target (mixed_pipeline_component component) premises with
    | Some (plan,recipe)=>t3_mixed_stage native target (mixed_pipeline_component component) premises plan recipe
    | None=>exact_mixed_stage target (mixed_pipeline_component component) end
    else match tr_pipeline_plan target (mixed_pipeline_component component) premises with
    | Some (plan,recipe)=>tr_mixed_stage native target (mixed_pipeline_component component) premises plan recipe
    | None=>match tn_pipeline_plan target (mixed_pipeline_component component) premises with
      | Some (plan,recipe)=>tn_mixed_stage native target (mixed_pipeline_component component) premises plan recipe
      | None=>match tre_pipeline_plan target (mixed_pipeline_component component) premises with
        | Some (plan,recipe)=>tre_mixed_stage native target (mixed_pipeline_component component) premises plan recipe
        | None=>match tri_pipeline_plan target (mixed_pipeline_component component) premises with
          | Some (plan,recipe)=>tri_mixed_stage native target (mixed_pipeline_component component) premises plan recipe
          | None=>match tmf_pipeline_plan target (mixed_pipeline_component component) premises with
            | Some (plan,recipe)=>tmf_mixed_stage native target (mixed_pipeline_component component) premises plan recipe
            | None=>match tmef_pipeline_plan target (mixed_pipeline_component component) premises with
              | Some (plan,recipe)=>tmef_mixed_stage native target (mixed_pipeline_component component) premises plan recipe
              | None=>exact_mixed_stage target (mixed_pipeline_component component) end end end end end end
  | PipelineTf32FlaggedPolicy _ flags=>match tp_pipeline_plan target (mixed_pipeline_component component) with
    | Some (plan,recipe)=>tp_mixed_stage native target (mixed_pipeline_component component) flags plan recipe
    | None=>exact_mixed_stage target (mixed_pipeline_component component) end
  | PipelineTf32PartialsPolicy _ premises grid=>match tmp_pipeline_plan target (mixed_pipeline_component component) premises grid with
    | Some (plan,recipe)=>tmp_mixed_stage native target (mixed_pipeline_component component) premises plan recipe
    | None=>exact_mixed_stage target (mixed_pipeline_component component) end end.
Lemma mixed_pipeline_stage_of_components : forall native target components,
  mixed_components target (map (mixed_pipeline_stage_of native target) components)=map mixed_pipeline_component components.
Proof.
  intros native target components;unfold mixed_components;rewrite map_map;apply map_ext;intros component.
  unfold mixed_pipeline_stage_of;destruct (mixed_pipeline_policy component) as [| |producers premises|producers flags|producers premises grid];[reflexivity| | | |].
  - destruct (tc_pipeline_plan _ _) as [[plan recipe]|];[reflexivity|].
    destruct (sg_pipeline_plan _ _) as [[plan recipe]|];[reflexivity|].
    destruct (tg_pipeline_plan _ _) as [[plan recipe]|];[reflexivity|].
    destruct (tq_pipeline_plan _ _) as [[plan recipe]|];[reflexivity|].
    destruct (tqe_pipeline_plan _ _) as [[plan recipe]|];reflexivity.
  - destruct (t3_pipeline_requestedb _ _).
    + destruct (t3_pipeline_plan _ _ _) as [[plan recipe]|];reflexivity.
    + destruct (tr_pipeline_plan _ _ _) as [[plan recipe]|];[reflexivity|].
    destruct (tn_pipeline_plan _ _ _) as [[plan recipe]|];[reflexivity|].
    destruct (tre_pipeline_plan _ _ _) as [[plan recipe]|];[reflexivity|].
    destruct (tri_pipeline_plan _ _ _) as [[plan recipe]|];[reflexivity|].
    destruct (tmf_pipeline_plan _ _ _) as [[plan recipe]|];[reflexivity|].
    destruct (tmef_pipeline_plan _ _ _) as [[plan recipe]|];reflexivity.
  - destruct (tp_pipeline_plan _ _) as [[plan recipe]|];reflexivity.
  - destruct (tmp_pipeline_plan _ _ _ _) as [[plan recipe]|];reflexivity.
Qed.
Lemma mixed_pipeline_declarations_sound : forall native target components earlier,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  mixed_pipeline_declarations_checkb target earlier components=true ->
  Forall (mixed_stage_sound target) (map (mixed_pipeline_stage_of native target) components) /\
  Forall (mixed_stage_progress target) (map (mixed_pipeline_stage_of native target) components).
Proof.
  intros native target components;induction components as [|component rest IH];intros earlier Conforming Responds Check;
    [split;constructor|].
  cbn [mixed_pipeline_declarations_checkb] in Check;cbn [map].
  unfold mixed_pipeline_stage_of at 1 3.
  destruct (mixed_pipeline_policy component) as [|producers|producers premises|producers flags|producers premises grid].
  - destruct (IH _ Conforming Responds Check) as [Sound Progress].
    split;constructor;[apply exact_mixed_stage_sound|exact Sound|apply exact_mixed_stage_progress|exact Progress].
  - apply Bool.andb_true_iff in Check as [_ Check].
    destruct (tc_pipeline_plan _ _) as [[plan recipe]|] eqn:Planned.
    + apply Bool.andb_true_iff in Check as [_ Check].
      destruct (IH _ Conforming Responds Check) as [Sound Progress].
      split;constructor;[apply tc_mixed_stage_sound|exact Sound|apply tc_mixed_stage_progress|exact Progress];assumption.
    + destruct (sg_pipeline_plan _ _) as [[plan recipe]|] eqn:SplitPlanned.
      * apply Bool.andb_true_iff in Check as [_ Check].
        destruct (IH _ Conforming Responds Check) as [Sound Progress].
        split;constructor;[apply sg_mixed_stage_sound|exact Sound|apply sg_mixed_stage_progress|exact Progress];assumption.
      * destruct (tg_pipeline_plan _ _) as [[plan recipe]|] eqn:ConvPlanned.
        -- apply Bool.andb_true_iff in Check as [Producers Check].
           unfold tg_producers_checkb in Producers;apply Bool.andb_true_iff in Producers as [Producers _].
           apply Bool.andb_true_iff in Producers as [NoBias _];apply Bool.negb_true_iff in NoBias.
           destruct (IH _ Conforming Responds Check) as [Sound Progress].
           split;constructor;[apply tg_mixed_stage_sound|exact Sound|apply tg_mixed_stage_progress|exact Progress];assumption.
        -- destruct (tq_pipeline_plan _ _) as [[plan recipe]|] eqn:PhasePlanned.
           ++ apply Bool.andb_true_iff in Check as [_ Check].
              destruct (IH _ Conforming Responds Check) as [Sound Progress].
              split;constructor;[apply tq_mixed_stage_sound|exact Sound|apply tq_mixed_stage_progress|exact Progress];assumption.
           ++ destruct (tqe_pipeline_plan _ _) as [[plan recipe]|] eqn:EpiloguePlanned.
              ** apply Bool.andb_true_iff in Check as [_ Check].
                 destruct (IH _ Conforming Responds Check) as [Sound Progress].
                 split;constructor;[apply tqe_mixed_stage_sound|exact Sound|apply tqe_mixed_stage_progress|exact Progress];assumption.
              ** (* the pre-split [wgmma] branch (#798) and the [wgmma] convolution branch: declared here by their exact
                    candidates; their own relations are [mixed_pipeline_stage_at] *)
                 destruct (wp_pipeline_plan _ _) as [[plan recipe]|].
                 --- apply Bool.andb_true_iff in Check as [_ Check].
                     destruct (IH _ Conforming Responds Check) as [Sound Progress].
                     split;constructor;[apply exact_mixed_stage_sound|exact Sound|apply exact_mixed_stage_progress|exact Progress].
                 --- destruct (wc_pipeline_plan _ _) as [[plan recipe]|].
                     { apply Bool.andb_true_iff in Check as [_ Check].
                       destruct (IH _ Conforming Responds Check) as [Sound Progress].
                       split;constructor;[apply exact_mixed_stage_sound|exact Sound|apply exact_mixed_stage_progress|exact Progress]. }
                     destruct (wpi_pipeline_plan _ _) as [[plan recipe]|].
                     { apply Bool.andb_true_iff in Check as [_ Check].
                       destruct (IH _ Conforming Responds Check) as [Sound Progress].
                       split;constructor;[apply exact_mixed_stage_sound|exact Sound|apply exact_mixed_stage_progress|exact Progress]. }
                     destruct (wce_pipeline_plan _ _) as [[plan recipe]|];
                       [|destruct (wcm_pipeline_plan _ _) as [[plan recipe]|];
                         [|destruct (wpe_pipeline_plan _ _) as [[plan recipe]|];
                           [|destruct (wci_pipeline_plan _ _) as [[plan recipe]|];
                             [|destruct (wcmm_pipeline_plan _ _) as [[plan recipe]|];
                               [|destruct (ww_pipeline_plan _ _) as [[plan recipe]|];
                                 [|destruct (vps_pipeline_plan _ _) as [[plan recipe]|];[|discriminate]]]]]]];
                     (apply Bool.andb_true_iff in Check as [_ Check];
                     destruct (IH _ Conforming Responds Check) as [Sound Progress];
                     split;constructor;[apply exact_mixed_stage_sound|exact Sound|apply exact_mixed_stage_progress|exact Progress]).
  - apply Bool.andb_true_iff in Check as [_ Check].
    destruct (t3_pipeline_requestedb _ _) eqn:ThreeRequested.
    + destruct (t3_pipeline_plan _ _ _) as [[plan recipe]|] eqn:ThreePlanned;[|discriminate].
      apply Bool.andb_true_iff in Check as [Producers Check].
      unfold tg_producers_checkb in Producers;apply Bool.andb_true_iff in Producers as [Producers _].
      apply Bool.andb_true_iff in Producers as [NoBias _];apply Bool.negb_true_iff in NoBias.
      destruct (IH _ Conforming Responds Check) as [Sound Progress].
      split;constructor;[apply t3_mixed_stage_sound|exact Sound|apply t3_mixed_stage_progress|exact Progress];assumption.
    + destruct (tr_pipeline_plan _ _ _) as [[plan recipe]|] eqn:RowPlanned.
      * apply Bool.andb_true_iff in Check as [Producers Check].
      unfold tg_producers_checkb in Producers;apply Bool.andb_true_iff in Producers as [Producers _].
      apply Bool.andb_true_iff in Producers as [NoBias _];apply Bool.negb_true_iff in NoBias.
      destruct (IH _ Conforming Responds Check) as [Sound Progress].
      split;constructor;[apply tr_mixed_stage_sound|exact Sound|apply tr_mixed_stage_progress|exact Progress];assumption.
      * destruct (tn_pipeline_plan _ _ _) as [[plan recipe]|] eqn:NarrowPlanned.
      -- apply Bool.andb_true_iff in Check as [Producers Check].
      unfold tg_producers_checkb in Producers;apply Bool.andb_true_iff in Producers as [Producers _].
      apply Bool.andb_true_iff in Producers as [NoBias _];apply Bool.negb_true_iff in NoBias.
      destruct (IH _ Conforming Responds Check) as [Sound Progress].
      split;constructor;[apply tn_mixed_stage_sound|exact Sound|apply tn_mixed_stage_progress|exact Progress];assumption.
      -- destruct (tre_pipeline_plan _ _ _) as [[plan recipe]|] eqn:EpiloguePlanned;
      [apply Bool.andb_true_iff in Check as [_ Check];
       destruct (IH _ Conforming Responds Check) as [Sound Progress];
       split;constructor;[apply tre_mixed_stage_sound|exact Sound|apply tre_mixed_stage_progress|exact Progress];assumption|].
      destruct (tri_pipeline_plan _ _ _) as [[plan recipe]|] eqn:InterleavePlanned;[|destruct (tmf_pipeline_plan _ _ _) as [[plan recipe]|] eqn:MmaPlanned;[|destruct (tmef_pipeline_plan _ _ _) as [[plan recipe]|] eqn:MmaEpiloguePlanned;[|discriminate];apply Bool.andb_true_iff in Check as [_ Check];destruct (IH _ Conforming Responds Check) as [Sound Progress];split;constructor;[apply tmef_mixed_stage_sound|exact Sound|apply tmef_mixed_stage_progress|exact Progress];assumption];apply Bool.andb_true_iff in Check as [_ Check];destruct (IH _ Conforming Responds Check) as [Sound Progress];split;constructor;[apply tmf_mixed_stage_sound|exact Sound|apply tmf_mixed_stage_progress|exact Progress];assumption].
      apply Bool.andb_true_iff in Check as [_ Check].
      destruct (IH _ Conforming Responds Check) as [Sound Progress].
      split;constructor;[apply tri_mixed_stage_sound|exact Sound|apply tri_mixed_stage_progress|exact Progress];assumption.
  - apply Bool.andb_true_iff in Check as [_ Check].
    destruct (tp_pipeline_plan _ _) as [[plan recipe]|] eqn:FlagPlanned;[|discriminate].
    apply Bool.andb_true_iff in Check as [Producers Check];apply Bool.andb_true_iff in Producers as [Flags Producers].
    unfold tg_producers_checkb in Producers;apply Bool.andb_true_iff in Producers as [Producers _].
    apply Bool.andb_true_iff in Producers as [NoBias _];apply Bool.negb_true_iff in NoBias.
    destruct (IH _ Conforming Responds Check) as [Sound Progress].
    split;constructor;[apply tp_mixed_stage_sound|exact Sound|apply tp_mixed_stage_progress|exact Progress];assumption.
  - apply Bool.andb_true_iff in Check as [_ Check].
    destruct (tmp_pipeline_plan _ _ _ _) as [[plan recipe]|] eqn:PartialsPlanned;[|discriminate].
    apply Bool.andb_true_iff in Check as [_ Check].
    destruct (IH _ Conforming Responds Check) as [Sound Progress].
    split;constructor;[eapply tmp_mixed_stage_sound|exact Sound|eapply tmp_mixed_stage_progress|exact Progress];eassumption.
Qed.

(** ** Soundness of the extracted mixed checker.
    For every accepted caller, under the TF32 device premises:
    - every stage's caller contract holds on the shared table;
    - the mixed pipeline has a result;
    - every result chains each stage's declared relation, from the memory that
      stage read, with every stage's contract and initialized-memory frame;
    - the modeled candidate pipeline is the composed exact source pipeline, as
      in [source_pipeline_bound_check_sound]. *)
Theorem source_mixed_pipeline_bound_check_sound : forall target components values entries evidence native,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  source_mixed_pipeline_bound_check target components values entries evidence=true ->
  let stages:=map (mixed_pipeline_stage_of native target) components in
  exists arguments,source_pipeline_arguments target (map mixed_pipeline_component components) values=Some arguments /\
    source_pipeline_callers target (map mixed_pipeline_component components) arguments entries /\
    (mixed_pipeline_conditions target stages arguments entries ->
      exists memory,mixed_pipeline_outcome target stages arguments entries memory) /\
    (forall memory,mixed_pipeline_conditions target stages arguments entries ->
      mixed_pipeline_outcome target stages arguments entries memory ->
      mixed_pipeline_chain target stages arguments entries memory) /\
    (forall memory,source_pipeline_outcome target true (map mixed_pipeline_component components) arguments entries memory ->
      source_pipeline_outcome target false (map mixed_pipeline_component components) arguments entries memory).
Proof.
  intros target components values entries evidence native Conforming Responds Check stages.
  pose proof (source_mixed_pipeline_bound_check_exact _ _ _ _ _ Check) as Exact.
  unfold source_mixed_pipeline_bound_check in Check;apply Bool.andb_true_iff in Check as [Check _].
  apply Bool.andb_true_iff in Check as [_ Declarations].
  destruct (mixed_pipeline_declarations_sound native _ _ _ Conforming Responds Declarations) as [Sound Progress].
  destruct (source_pipeline_bound_check_sound _ _ _ _ _ Exact) as [arguments [Arguments [Callers [_ Candidate]]]].
  assert (StageCallers:source_pipeline_callers target (mixed_components target stages) arguments entries)
    by (unfold stages;rewrite mixed_pipeline_stage_of_components;exact Callers).
  exists arguments;split;[exact Arguments|split;[exact Callers|split;[|split;[|exact Candidate]]]].
  - intros Conditions;apply mixed_pipeline_complete;assumption.
  - intros memory Conditions Outcome;apply mixed_pipeline_chained;assumption.
Qed.

(** A budget stage after exact stages: the memory it reads is the result of
    the composed exact source prefix, so its budget is relative to the exact
    intermediate. *)
Theorem source_mixed_pipeline_exact_prefix : forall native target prefix rest arguments following entries memory,
  Forall (fun component=>mixed_pipeline_policy component=PipelineExactPolicy) prefix ->
  List.length arguments=List.length prefix ->
  mixed_pipeline_chain target (map (mixed_pipeline_stage_of native target) (prefix++rest)) (arguments++following) entries memory ->
  exists intermediate,source_pipeline_run target false (map mixed_pipeline_component prefix) arguments entries intermediate /\
    mixed_pipeline_chain target (map (mixed_pipeline_stage_of native target) rest) following intermediate memory.
Proof.
  intros native target prefix rest arguments following entries memory Exact Length Chain.
  assert (Prefix:map (mixed_pipeline_stage_of native target) prefix=map (exact_mixed_stage target) (map mixed_pipeline_component prefix)).
  { rewrite map_map;apply map_ext_in;intros component Member.
    unfold mixed_pipeline_stage_of;rewrite (proj1 (Forall_forall _ _) Exact _ Member);reflexivity. }
  rewrite map_app,Prefix in Chain.
  apply (mixed_chain_exact_prefix target _ _ arguments following);[rewrite length_map;exact Length|exact Chain].
Qed.

(** ** The im2col [wgmma] conv with half-tile fragment moments in its store (#988, moments part;
    emit/WgmmaConvMomentsPlan.v, numerics/output/WgmmaConvMomentsRefinement.v).
    The source is the retained serial reference; its machine is the rows-guarded fused machine
    ([WgmmaFoldFragments.wmf_fold_run_rows]) at the stage's native launch. The relation: the source memory is the
    caller memory with the active rows' [y] words and their slots' (s1, s2) pairs written ([wcmm_reference]); the
    result is the published log; every [y] word and every slot pair of an active row is published; under the
    guard-free precondition every published word is a raw [y] word within the conv budget of the source chain, or a
    fragment fold ([WgmmaFoldFragments.wmf_fold]) of raw [y] words of its row, from the row's anchor word. *)
From Kcert.Analyses.tf32conv Require Import WgmmaConvMomentsRecipe.
From Kcert.Analyses.numerics Require Import WgmmaFoldFragments.
From Kcert.Emit Require Import WgmmaConvMomentsPlan.
From Kcert.Numerics.output Require Import WgmmaConvMomentsRefinement.

Definition wcmm_stage_result native target (plan:wcmm_print_plan) (r:wcmm_recipe) values entries result : Prop :=
  let s:=wcp_shape (wcmmp_conv plan) in let g:=wcp_geometry (wcmmp_conv plan) in let grid:=wcp_grid (wcmmp_conv plan) in
  let cfg:=source_contract_memory target in let ctx:=source_subgroup_context target in let mem:=listed_memory entries in
  let slots:=wcmmp_slots plan in let ybase:=Z.to_nat (wcmmp_ybase plan) in
  exists rows ov xv wv av alloc base actions state,
    wcmm_views r values rows ov xv wv av /\ mem (view_allocation ov)=Some alloc /\
    (wc_base_validb s base=true /\
      wmf_fold_run_rows native s g rows (wc_plan s grid base) grid (tc_view_words cfg ctx mem wv)
        (tc_view_words cfg ctx mem xv) slots ybase (tc_view_words cfg ctx mem av) actions wc_initial state) /\
    wc_schedule_exhausted (wc_tiles s g rows) grid state /\
    byte_memory_equiv result (wp_log_memory cfg mem ov alloc (wc_log state)) /\
    (forall i,In i (wcmm_written s rows slots ybase) -> exists word,In (i,word) (wc_log state)).

Definition wcmm_log_related params s rows slots ybase anchor w x log :=
  exists raw,(forall j word,In (j,word) raw -> wc_published_related params s w x rows j word) /\
    forall i out,In (i,out) log -> In (i,out) raw \/
      wmf_rows_partial_words (tg_out_plane s) (tg_out_channels s) rows slots ybase anchor raw i out.

Definition wcmm_stage_relation params target (plan:wcmm_print_plan) (r:wcmm_recipe) values entries source result : Prop :=
  let s:=wcp_shape (wcmmp_conv plan) in let cfg:=source_contract_memory target in
  let ctx:=source_subgroup_context target in let mem:=listed_memory entries in
  let slots:=wcmmp_slots plan in let ybase:=Z.to_nat (wcmmp_ybase plan) in
  exists rows ov xv wv av alloc log,wcmm_views r values rows ov xv wv av /\ mem (view_allocation ov)=Some alloc /\
    byte_memory_equiv source (wcmm_reference s slots ybase cfg ctx mem xv wv av ov alloc rows) /\
    (byte_memory_equiv result (wp_log_memory cfg mem ov alloc log) /\
     (forall i,In i (wcmm_written s rows slots ybase) -> exists word,In (i,word) log)) /\
    let w:=tc_view_words cfg ctx mem wv in let x:=tc_view_words cfg ctx mem xv in
    wc_stage_precondition true s rows w x ->
    wcmm_log_related params s rows slots ybase (tc_view_words cfg ctx mem av) w x log.

Definition wcmm_mixed_stage params native target (component:source_pipeline_component target) plan r :
    mixed_pipeline_stage target :=
  {|mixed_stage_component:=component;mixed_stage_result:=wcmm_stage_result native target plan r;
    mixed_stage_relation:=wcmm_stage_relation params target plan r;
    mixed_stage_condition:=fun _ _=>True|}.

Lemma wcmm_pipeline_plan_premises target component plan r :
  wcmm_pipeline_plan target component=Some (plan,r) ->
  let session:=pipeline_session _ component in let original:=source_api_native_origin target session in
  exists sites f,wcmm_native_plan_of (Some original) (tc_pipeline_bits target)
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites f=Some (plan,r) /\
    contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session)
      (stage_source _ _ _ _ _ (pipeline_handle _ component))=Some sites.
Proof.
  intros H session original;unfold wcmm_pipeline_plan in H. destruct (wp_pipeline_targetb target);[|discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|] eqn:Sites;[|discriminate].
  destruct (normalized_single_function _) as [f|];[|discriminate].
  destruct (pipeline_native_dimensions _ component) as [dims|];[|discriminate].
  exists sites,(wci_scheduled_function dims f);split;assumption || reflexivity.
Qed.

Lemma wcmm_output_caller_result values entries ov alloc cells :
  listed_memory entries (view_allocation ov)=Some alloc ->
  byte_memory_equiv (caller_result (serial_input values entries)
    (subgroup_output_memory (listed_memory entries) (view_allocation ov) alloc cells))
    (subgroup_output_memory (listed_memory entries) (view_allocation ov) alloc cells).
Proof.
  intros Present id.
  unfold caller_result;cbn [serial_input input_caller].
  destruct (existsb (fun entry=>Nat.eqb id (entry_identity entry)) entries) eqn:Listed.
  - destruct (subgroup_output_memory _ _ _ _ id);[apply allocation_equiv_refl|exact I].
  - unfold subgroup_output_memory,replace_allocation.
    assert (Absent:forall other,listed_memory entries id=Some other -> False).
    { intros other Lookup.
      destruct (lookup_allocation_entry _ _ _ Lookup) as [entry [Member [Identity _]]].
      assert (existsb (fun entry=>Nat.eqb id (entry_identity entry)) entries=true)
        by (apply existsb_exists;exists entry;split;[exact Member|apply Nat.eqb_eq;symmetry;exact Identity]).
      congruence. }
    destruct (Nat.eqb id (view_allocation ov)) eqn:Same.
    + apply Nat.eqb_eq in Same;subst id;exfalso;exact (Absent _ Present).
    + destruct (listed_memory entries id) as [other|] eqn:Lookup;[exfalso;exact (Absent _ eq_refl)|exact I].
Qed.

Theorem wcmm_mixed_stage_sound : forall params,tc_profile_admissible params -> forall native target component plan r,
  wgmma_tf32_numerical_conformance params native -> wcmm_pipeline_plan target component=Some (plan,r) ->
  mixed_stage_sound target (wcmm_mixed_stage params native target component plan r).
Proof.
  intros params Profile native target component plan r Device Planned values entries result Caller Cond Result.
  destruct (wcmm_pipeline_plan_premises _ _ _ _ Planned) as [sites [f [Selected Sites]]].
  destruct (source_api_tf32_wgmma_conv_moments_refinement_views_at params Profile target (pipeline_session _ component)
    _ sites _ f plan r values entries native Device Selected Sites (pipeline_component_input_check _ _ _ _ Caller))
    as [rows [ov [xv [wv [av [alloc [final [Views [Execute [Present [Bytes [_ [_ Machine]]]]]]]]]]]]].
  destruct Result as [n [o [x [w [a [al [base [actions [state [V [P [[_ Run] [_ [Result Covered]]]]]]]]]]]]]].
  destruct (wcmm_views_unique _ _ _ _ _ _ _ _ _ _ _ _ V Views) as [-> [-> [-> [-> ->]]]].
  rewrite Present in P;injection P as <-.
  destruct (pipeline_component_source_execution _ _ _ _ _ Caller Execute) as [source [Outcome Source]].
  exists source;split;[exact Outcome|split].
  - exists rows,ov,xv,wv,av,alloc,(wc_log state). do 2 (split;[assumption|]). split.
    + eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact Source|].
      eapply byte_memory_equiv_trans;[apply caller_result_equiv;exact Bytes|].
      apply wcmm_output_caller_result,Present.
    + split;[exact (conj Result Covered)|]. cbv zeta;intros Pre.
      destruct (Machine base actions state Pre Run) as [raw [_ [_ [Cover Words]]]].
      exists (wc_log raw);split;[exact Words|exact Cover].
  - eapply memory_initialized_extension_trans;[apply wp_log_memory_extension;exact Present|].
    apply initialized_extension_equiv,byte_memory_equiv_sym;exact Result.
Qed.

Theorem wcmm_mixed_stage_progress : forall params,tc_profile_admissible params -> forall native target component plan r,
  wgmma_tf32_numerical_conformance params native -> wgmma_tf32_native_responds native ->
  wcmm_pipeline_plan target component=Some (plan,r) ->
  mixed_stage_progress target (wcmm_mixed_stage params native target component plan r).
Proof.
  intros params Profile native target component plan r Device Responds Planned values entries Caller Cond.
  destruct (wcmm_pipeline_plan_premises _ _ _ _ Planned) as [sites [f [Selected Sites]]].
  destruct (source_api_tf32_wgmma_conv_moments_refinement_views_at params Profile target (pipeline_session _ component)
    _ sites _ f plan r values entries native Device Selected Sites (pipeline_component_input_check _ _ _ _ Caller))
    as [rows [ov [xv [wv [av [alloc [final [Views [_ [Present [_ [Uniform _]]]]]]]]]]]].
  set (read:=tc_view_words (source_contract_memory target) (source_subgroup_context target) (listed_memory entries)).
  assert (Valid:forall view,tc_words_valid (read view)) by (intros view i;apply tc_load_word_valid).
  destruct (wcmm_native_plan_sound _ _ _ _ _ _ _ Selected) as [Checked [_ [_ [_ [OC [Depth [_
    [grid [pp [xe [we [oe [ae [site [-> [_ [_ G0]]]]]]]]]]]]]]]]].
  destruct (wcmm_check_recipe_sound _ _ Checked) as [_ [_ [_ [_ [_ [Facts _]]]]]].
  cbn [wcmm_make_plan wcmmp_conv wcp_shape wcp_geometry wcp_grid wcmmp_slots wcmmp_ybase] in *.
  pose proof (wc_machine_grid_positive (wcmm_shape r) grid G0) as GridPos.
  destruct (wmf_rows_complete_run native (wcmm_shape r) wc_i2_geometry rows
    (wc_machine_grid (wcmm_shape r) (Z.to_nat grid)) (read wv) (read xv) (Z.to_nat (wcmm_slot_count r))
    (Z.to_nat (wcmm_ybase r)) (read av) Responds (Valid _) (Valid _) (tgf_shape _ _ _ Facts) Depth eq_refl GridPos
    ltac:(lia) Uniform) as [actions [state [Run [Done Complete]]]].
  eexists;exists rows,ov,xv,wv,av,alloc,0%Z,actions,state.
  do 2 (split;[assumption|]). split;[split;[apply wc_printed_zero_base;auto|exact Run]|].
  split;[exact Done|];split;[apply byte_memory_equiv_refl|exact Complete].
Qed.

Theorem wcmm_mixed_stage_sound_split : forall params,wsp_profile_admissible params ->
  forall native target component plan recipe,
  wgmma_tf32_numerical_conformance params native ->
  wcmm_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_sound target (wcmm_mixed_stage params native target component plan recipe).
Proof.
  intros params Admissible;destruct (wc_split_profile_admissible params Admissible) as [Wg Tc].
  exact (wcmm_mixed_stage_sound params Tc).
Qed.
Theorem wcmm_mixed_stage_progress_split : forall params,wsp_profile_admissible params ->
  forall native target component plan recipe,
  wgmma_tf32_numerical_conformance params native -> wgmma_tf32_native_responds native ->
  wcmm_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_progress target (wcmm_mixed_stage params native target component plan recipe).
Proof.
  intros params Admissible;destruct (wc_split_profile_admissible params Admissible) as [Wg Tc].
  exact (wcmm_mixed_stage_progress params Tc).
Qed.
Theorem wcmm_mixed_stage_sound_documented : forall native target component plan recipe,
  h100_wgmma_tf32_documented_conformance native ->
  wcmm_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_sound target (wcmm_mixed_stage wgmma_tf32_documented_parameters native target component plan recipe).
Proof. exact (wcmm_mixed_stage_sound_split _ wgmma_documented_split_admissible). Qed.
Theorem wcmm_mixed_stage_progress_documented : forall native target component plan recipe,
  h100_wgmma_tf32_documented_conformance native -> h100_wgmma_tf32_native_responds native ->
  wcmm_pipeline_plan target component=Some (plan,recipe) ->
  mixed_stage_progress target (wcmm_mixed_stage wgmma_tf32_documented_parameters native target component plan recipe).
Proof. exact (wcmm_mixed_stage_progress_split _ wgmma_documented_split_admissible). Qed.

From Kcert.Analyses.tf32conv Require Import WgmmaVolumePhaseSlice.
From Kcert.Emit Require Import WgmmaVolumePhaseSlicePrinter.
From Kcert.Numerics.output Require Import WgmmaVolumePhaseSliceRefinement.

Definition vps_log slice (word:nat->Z->Z) (log:list (nat*Z)) :=
  map (fun '(index,raw)=>(Z.to_nat (vps_phase slice*vps_slice_words+Z.of_nat index),word index raw)) log.

Lemma vps_log_frame cfg slice word log cells rows address :
  (0<=vps_phase slice<8)%Z -> (0<=Z.of_nat rows<=vps_rows)%Z ->
  (forall index raw,In (index,raw) log -> (Z.of_nat index<Z.of_nat rows*vps_plane)%Z) ->
  (address<4*vps_phase slice*vps_slice_words \/
    4*(vps_phase slice*vps_slice_words+Z.of_nat rows*vps_plane)<=address)%Z ->
  wp_log_cells cfg (vps_log slice word log) cells address=cells address.
Proof.
  intros Phase Rows. induction log as [|[index raw] rest IH];intros Inside Outside;[reflexivity|].
  cbn [vps_log map wp_log_cells].
  pose proof (vps_active_index (vps_phase slice) (Z.of_nat rows) index Rows (Inside index raw (or_introl eq_refl)))
    as [Left Right].
  rewrite Z2Nat.id by (unfold vps_slice_words,vps_rows,vps_plane;lia).
  rewrite write_bytes_frame.
  - apply IH;[intros i value Member;apply (Inside i value);right;exact Member|exact Outside].
  - rewrite encode_integer_length. cbn [storage_bytes].
    change (address<4*(vps_phase slice*vps_slice_words+Z.of_nat index) \/
      4*(vps_phase slice*vps_slice_words+Z.of_nat index)+4<=address)%Z.
    unfold vps_slice_words,vps_rows,vps_plane in *;lia.
Qed.

Definition vps_stage_result native target (plan:wce_print_plan) slice values entries result : Prop :=
  let recipe:=vps_epilogue_plan (vps_original slice) slice in let conv:=wcep_conv plan in let shape:=vps_shape slice in
  let grid:=wcp_grid conv in let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in let word:=tge_recipe_word cfg context memory values shape recipe in
  exists rows output xview wview allocation actions state,
    tg_stage_views (tger_conv recipe) values rows output xview wview /\
    memory (view_allocation output)=Some allocation /\
    wcv_run native shape rows (wc_plan shape grid 0) grid (tc_view_words cfg context memory wview)
      (tc_view_words cfg context memory xview) actions wc_initial state /\
    wc_schedule_exhausted (wcv_tiles shape rows) grid state /\
    wg_stage_covered rows (tg_out_plane shape) (wc_log state) /\
    byte_memory_equiv result (wp_log_memory cfg memory output allocation (vps_log slice word (wc_log state))).

Definition vps_stage_relation params target slice values entries source result : Prop :=
  let recipe:=vps_epilogue_plan (vps_original slice) slice in let shape:=vps_shape slice in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in let memory:=listed_memory entries in
  let word:=tge_recipe_word cfg context memory values shape recipe in
  exists rows output xview wview allocation (log:list (nat*Z)),
    tg_stage_views (tger_conv recipe) values rows output xview wview /\
    memory (view_allocation output)=Some allocation /\
    byte_memory_equiv source (tg_scatter_reference shape (vps_address_at slice) cfg context memory values recipe output xview wview allocation rows) /\
    wg_stage_covered rows (tg_out_plane shape) log /\
    byte_memory_equiv result (wp_log_memory cfg memory output allocation (vps_log slice word log)) /\
    (forall address,(address<4*vps_phase slice*vps_slice_words \/
      4*(vps_phase slice*vps_slice_words+Z.of_nat rows*vps_plane)<=address)%Z ->
      wp_log_cells cfg (vps_log slice word log) (allocation_cells allocation) address=allocation_cells allocation address) /\
    let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
    wc_stage_precondition true shape rows w x ->
    forall index value,In (index,value) log -> wc_published_related params shape w x rows index value.

Definition vps_mixed_stage params native target component plan slice : mixed_pipeline_stage target :=
  {|mixed_stage_component:=component;mixed_stage_result:=vps_stage_result native target plan slice;
    mixed_stage_relation:=vps_stage_relation params target slice;
    mixed_stage_condition:=fun _ _=>True|}.

Lemma vps_pipeline_plan_premises target component plan slice :
  vps_pipeline_plan target component=Some (plan,slice) ->
  let session:=pipeline_session _ component in let origin:=source_api_native_origin target session in
  exists sites function,
    vps_native_plan_of (Some origin) (tc_pipeline_bits target)
      (native_noalias_mask (map snd (subgroup_origin_parameters origin)) (session_schema _ session)) sites function=Some (plan,slice) /\
    contract_native_bound_plan Index64 (subgroup_origin_parameters origin) (session_schema _ session)
      (stage_source _ _ _ _ _ (pipeline_handle _ component))=Some sites.
Proof.
  intros Planned session origin. unfold vps_pipeline_plan in Planned.
  destruct (wp_pipeline_targetb target);[|discriminate].
  destruct (pipeline_native_dimensions _ component) as [dims|];[|discriminate].
  unfold vps_module_plan in Planned.
  destruct (wci_scheduled_module _ _) as [virtual|];[|discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|] eqn:Sites;[|discriminate].
  destruct (module_items virtual) as [|item items];[discriminate|].
  destruct item as [reference|gpu|unsupported];try discriminate.
  destruct items as [|extra rest];[|discriminate].
  destruct (gpu_module_functions gpu) as [|function [|extra rest]];try discriminate.
  destruct (vps_native_plan_of _ _ _ _ _) as [[selected found]|] eqn:Selected;[|discriminate].
  injection Planned as <- <-. exists sites,function;split;assumption || reflexivity.
Qed.

Theorem vps_mixed_stage_sound params native target component plan slice :
  tc_profile_admissible params -> wgmma_tf32_numerical_conformance params native ->
  vps_pipeline_plan target component=Some (plan,slice) ->
  mixed_stage_sound target (vps_mixed_stage params native target component plan slice).
Proof.
  intros Profile Conforming Planned values entries result Caller _ Result.
  destruct (vps_pipeline_plan_premises _ _ _ _ Planned) as [sites [function [Selected Bound]]].
  destruct (vps_native_plan_sound _ _ _ _ _ _ _ Selected) as [Checked _].
  pose proof (vps_check_original _ _ Checked) as Original.
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct (vps_source_refinement target (pipeline_session _ component) _ sites _ function plan slice values entries Selected Bound Input)
    as (rows & output & xview & wview & allocation & final & Rows & X & W & O & Execute & Present & Final & Shape & Active).
  cbn [vps_mixed_stage mixed_stage_result] in Result.
  destruct Result as (rows' & output' & xview' & wview' & allocation' & actions & state & Views & Present' & Run & _ & Cover & Equal).
  destruct (tg_stage_views_unique (vps_convolution function slice) _ _ _ _ _ _ _ _ _
    (conj Rows (conj X (conj W O))) Views) as [-> [-> [-> ->]]].
  rewrite Present in Present';injection Present' as <-.
  destruct (pipeline_component_source_execution _ _ _ _ _ Caller Execute) as [source [Outcome Source]].
  exists source;split;[exact Outcome|split].
  - exists rows,output,xview,wview,allocation,(wc_log state).
    split;[exact (conj Rows (conj X (conj W O)))|split;[exact Present|split;[|split;[exact Cover|split;[exact Equal|split]]]]].
    + rewrite Original. eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact Source|].
      eapply byte_memory_equiv_trans;[apply caller_result_equiv;exact Final|].
      apply tgi_stage_memory_caller_result;exact Present.
    + intros address Outside. apply (vps_log_frame _ _ _ _ _ rows);[|exact Active| |exact Outside].
      * exact (proj1 (proj2 (proj2 (vps_check_recipe_sound _ _ Checked)))).
      * intros index value Stored.
        pose proof (tg_out_plane_positive _ (tg_shape_validb_facts _ Shape)) as Plane.
        pose proof (vps_native_indices _ _ _ _ _ _ _ _ wc_initial state Plane (fun _ _ member=>False_rect _ member) Run index value Stored) as Inside.
        destruct (vps_check_recipe_sound _ _ Checked) as [_ [_ [_ [_ [_ [Geometry _]]]]]].
        apply Nat2Z.inj_lt in Inside;rewrite Nat2Z.inj_mul,(vps_checked_plane _ Geometry) in Inside;exact Inside.
    + cbv zeta;intros Domain. destruct (Domain eq_refl) as [Wbelow Xbelow].
      eapply wcv_initial_run_outputs_related_at;[exact Profile|exact Shape|
        exact (fun n=>tc_load_word_valid _ _ _ _ _)|exact (fun n=>tc_load_word_valid _ _ _ _ _)|
        exact Wbelow|exact Xbelow|exact Conforming|exact Run].
  - eapply memory_initialized_extension_trans;[apply wp_log_memory_extension;exact Present|].
    apply initialized_extension_equiv,byte_memory_equiv_sym;exact Equal.
Qed.

Theorem vps_mixed_stage_progress params native target component plan slice :
  wgmma_tf32_native_responds native -> vps_pipeline_plan target component=Some (plan,slice) ->
  mixed_stage_progress target (vps_mixed_stage params native target component plan slice).
Proof.
  intros Responds Planned values entries Caller _.
  destruct (vps_pipeline_plan_premises _ _ _ _ Planned) as [sites [function [Selected Bound]]].
  destruct (vps_native_plan_sound _ _ _ _ _ _ _ Selected) as (Checked & _ & _ & Volume & grid & ie & we & upper & Grid & Conv & _ & _).
  destruct (vps_source_refinement target (pipeline_session _ component) _ sites _ function plan slice values entries Selected Bound
    (pipeline_component_input_check _ _ _ _ Caller))
    as (rows & output & xview & wview & allocation & final & Rows & X & W & O & _ & Present & _).
  set (read:=tc_view_words (source_contract_memory target) (source_subgroup_context target) (listed_memory entries)).
  assert (Valid:forall view,tc_words_valid (read view)) by (intros view i;apply tc_load_word_valid).
  set (shape:=vps_shape slice). set (machine:=wc_machine_grid shape (Z.to_nat grid)).
  assert (Printed:wc_printedb shape=true) by
    (unfold wc_printedb,shape;rewrite Volume;apply Bool.orb_true_r).
  pose proof (wc_printed_channels _ Printed) as OC.
  destruct (wc_volume_complete_run native shape rows machine (read wview) (read xview) Responds
    (Valid _) (Valid _) (wc_machine_grid_positive shape grid Grid) OC) as [actions [state [Run [Done Cover]]]].
  eexists;exists rows,output,xview,wview,allocation,actions,state.
  split;[exact (conj Rows (conj X (conj W O)))|split;[exact Present|]].
  rewrite Conv. split;[exact Run|split;[exact Done|split;[exact Cover|apply byte_memory_equiv_refl]]].
Qed.

(** ** The mixed checker with the pre-split [wgmma] stage (#798, part C).
    [mixed_pipeline_stage_at params wnative native] declares the pre-split stage of a component whose checker branch
    is the pre-split one ([mixed_pipeline_wp_plan]) as [wp_mixed_stage params wnative], and every other component
    as [mixed_pipeline_stage_of native]. It is parameterized over the [wgmma] profile [params] and its instruction
    relation [wnative]; the [mma.sync] premises on [native] are needed only when the pipeline has a budget stage of
    the [mma.sync] kernels ([mixed_pipeline_mma_stageb]). On a target without the [wgmma] and TMA capabilities,
    every A100 target among them, it is [mixed_pipeline_stage_of native]
    ([mixed_pipeline_stage_at_without_wgmma]). *)
Definition mixed_pipeline_stage_at params wnative native target (component:source_mixed_pipeline_component target) :
    mixed_pipeline_stage target :=
  match mixed_pipeline_wp_plan target component with
  | Some (plan,recipe)=>wp_mixed_stage params wnative target (mixed_pipeline_component component) plan recipe
  | None=>match mixed_pipeline_wc_plan target component with
    | Some (plan,recipe)=>wc_mixed_stage params wnative target (mixed_pipeline_component component) plan recipe
    | None=>match mixed_pipeline_wpi_plan target component with
      | Some (plan,recipe)=>wpi_mixed_stage params wnative target (mixed_pipeline_component component) plan recipe
      | None=>match mixed_pipeline_wce_plan target component with
        | Some (plan,recipe)=>wce_mixed_stage params wnative target (mixed_pipeline_component component) plan recipe
        | None=>match mixed_pipeline_wcm_plan target component with
          | Some (plan,r)=>wcm_mixed_stage params wnative target (mixed_pipeline_component component) plan r
          | None=>match mixed_pipeline_wpe_plan target component with
            | Some (plan,recipe)=>wpe_mixed_stage params wnative target (mixed_pipeline_component component) plan recipe
            | None=>match mixed_pipeline_wci_plan target component with
              | Some (plan,r)=>wci_mixed_stage params wnative target (mixed_pipeline_component component) plan r
              | None=>match mixed_pipeline_wcmm_plan target component with
                | Some (plan,r)=>wcmm_mixed_stage params wnative target (mixed_pipeline_component component) plan r
                | None=>match mixed_pipeline_ww_plan target component with
                  | Some (plan,recipe)=>ww_mixed_stage params wnative target (mixed_pipeline_component component) plan recipe
                  | None=>match mixed_pipeline_vps_plan target component with
                    | Some (plan,slice)=>vps_mixed_stage params wnative target (mixed_pipeline_component component) plan slice
                    | None=>mixed_pipeline_stage_of native target component end end end end end end end end end end.
Lemma mixed_pipeline_stage_at_none : forall params wnative native target component,
  mixed_pipeline_wp_plan target component=None -> mixed_pipeline_wc_plan target component=None ->
  mixed_pipeline_wpi_plan target component=None -> mixed_pipeline_wce_plan target component=None -> mixed_pipeline_wcm_plan target component=None ->
  mixed_pipeline_wpe_plan target component=None -> mixed_pipeline_wci_plan target component=None ->
  mixed_pipeline_wcmm_plan target component=None -> mixed_pipeline_ww_plan target component=None ->
  mixed_pipeline_vps_plan target component=None ->
  mixed_pipeline_stage_at params wnative native target component=mixed_pipeline_stage_of native target component.
Proof.
  intros params wnative native target component None_ NoneC NoneI NoneE NoneM NoneP NonePhase NoneMoments NoneWide NoneOwned;
    unfold mixed_pipeline_stage_at;rewrite None_,NoneC,NoneI,NoneE,NoneM,NoneP,NonePhase,NoneMoments,NoneWide,NoneOwned;reflexivity.
Qed.
Theorem mixed_pipeline_stage_at_without_wgmma : forall params wnative native target component,
  wp_pipeline_targetb target=false ->
  mixed_pipeline_stage_at params wnative native target component=mixed_pipeline_stage_of native target component.
Proof.
  intros;apply mixed_pipeline_stage_at_none;
    [apply mixed_pipeline_wp_plan_without_wgmma|apply mixed_pipeline_wc_plan_without_wgmma|
     apply mixed_pipeline_wpi_plan_without_wgmma|apply mixed_pipeline_wce_plan_without_wgmma|apply mixed_pipeline_wcm_plan_without_wgmma|
     apply mixed_pipeline_wpe_plan_without_wgmma|apply mixed_pipeline_wci_plan_without_wgmma|
     apply mixed_pipeline_wcmm_plan_without_wgmma|apply mixed_pipeline_ww_plan_without_wgmma|
     apply mixed_pipeline_vps_plan_without_wgmma];assumption.
Qed.
Lemma mixed_pipeline_stage_at_components : forall params wnative native target components,
  mixed_components target (map (mixed_pipeline_stage_at params wnative native target) components)=
  map mixed_pipeline_component components.
Proof.
  intros params wnative native target components;unfold mixed_components;rewrite map_map;apply map_ext;intros component.
  unfold mixed_pipeline_stage_at;destruct (mixed_pipeline_wp_plan target component) as [[plan recipe]|];[reflexivity|].
  destruct (mixed_pipeline_wc_plan target component) as [[plan recipe]|];[reflexivity|].
  destruct (mixed_pipeline_wpi_plan target component) as [[plan recipe]|];[reflexivity|].
  destruct (mixed_pipeline_wce_plan target component) as [[plan recipe]|];[reflexivity|].
  destruct (mixed_pipeline_wcm_plan target component) as [[plan recipe]|];[reflexivity|].
  destruct (mixed_pipeline_wpe_plan target component) as [[plan recipe]|];[reflexivity|].
  destruct (mixed_pipeline_wci_plan target component) as [[plan recipe]|];[reflexivity|].
  destruct (mixed_pipeline_wcmm_plan target component) as [[plan recipe]|];[reflexivity|].
  destruct (mixed_pipeline_ww_plan target component) as [[plan recipe]|];[reflexivity|].
  destruct (mixed_pipeline_vps_plan target component) as [[plan slice]|];[reflexivity|].
  pose proof (mixed_pipeline_stage_of_components native target [component]) as One.
  cbn [mixed_components map] in One;injection One as One;exact One.
Qed.
Lemma mixed_pipeline_declarations_sound_at : forall params,wsp_profile_admissible params ->
  forall wnative native target components earlier,
  wgmma_tf32_numerical_conformance params wnative -> wgmma_tf32_native_responds wnative ->
  (existsb (mixed_pipeline_mma_stageb target) components=true ->
    a100_mma_tf32_numerical_conformance native /\ mma_tf32_native_responds native) ->
  mixed_pipeline_declarations_checkb target earlier components=true ->
  Forall (mixed_stage_sound target) (map (mixed_pipeline_stage_at params wnative native target) components) /\
  Forall (mixed_stage_progress target) (map (mixed_pipeline_stage_at params wnative native target) components).
Proof.
  intros params Admissible wnative native target components;induction components as [|component rest IH];
    intros earlier WConforming WResponds Premises Check;[split;constructor|].
  assert (RestPremises:existsb (mixed_pipeline_mma_stageb target) rest=true ->
    a100_mma_tf32_numerical_conformance native /\ mma_tf32_native_responds native).
  { intros Rest;apply Premises;cbn [existsb];rewrite Rest;apply Bool.orb_true_r. }
  cbn [mixed_pipeline_declarations_checkb] in Check;cbn [map].
  destruct (mixed_pipeline_wp_plan target component) as [[plan recipe]|] eqn:WPlanned.
  - (* the pre-split stage *)
    destruct (mixed_pipeline_wp_plan_some _ _ _ _ WPlanned)
      as [[producers Policy] [NoThree [NoTc [NoSg [NoTg [NoTq [NoTqe Planned]]]]]]].
    rewrite Policy,NoThree,NoTc,NoSg,NoTg,NoTq,NoTqe,Planned in Check.
    apply Bool.andb_true_iff in Check as [_ Check];apply Bool.andb_true_iff in Check as [_ Check].
    destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress].
    unfold mixed_pipeline_stage_at at 1 3;rewrite WPlanned.
    split;constructor;[apply wp_mixed_stage_sound|exact Sound|apply wp_mixed_stage_progress|exact Progress];assumption.
  - destruct (mixed_pipeline_wc_plan target component) as [[plan recipe]|] eqn:CPlanned.
    { (* the [wgmma] convolution stage *)
      destruct (mixed_pipeline_wc_plan_some _ _ _ _ CPlanned)
        as [[producers Policy] [NoThree [NoTc [NoSg [NoTg [NoTq [NoTqe [NoWp Planned]]]]]]]].
      rewrite Policy,NoThree,NoTc,NoSg,NoTg,NoTq,NoTqe,NoWp,Planned in Check.
      apply Bool.andb_true_iff in Check as [_ Check];apply Bool.andb_true_iff in Check as [Producers Check].
      unfold tg_producers_checkb in Producers;apply Bool.andb_true_iff in Producers as [Producers _].
      apply Bool.andb_true_iff in Producers as [NoBias _];apply Bool.negb_true_iff in NoBias.
      destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress].
      unfold mixed_pipeline_stage_at at 1 3;rewrite WPlanned,CPlanned.
      split;constructor;[apply wc_mixed_stage_sound_split|exact Sound|apply wc_mixed_stage_progress_split|exact Progress];
        assumption. }
    destruct (mixed_pipeline_wpi_plan target component) as [[plan recipe]|] eqn:IPlanned.
    { (* the in-kernel pre-split stage *)
      destruct (mixed_pipeline_wpi_plan_some _ _ _ _ IPlanned)
        as [[producers Policy] [NoThree [NoTc [NoSg [NoTg [NoTq [NoTqe [NoWp [NoWc Planned]]]]]]]]].
      rewrite Policy,NoThree,NoTc,NoSg,NoTg,NoTq,NoTqe,NoWp,NoWc,Planned in Check.
      apply Bool.andb_true_iff in Check as [_ Check];apply Bool.andb_true_iff in Check as [_ Check].
      destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress].
      unfold mixed_pipeline_stage_at at 1 3;rewrite WPlanned,CPlanned,IPlanned.
      split;constructor;[apply wpi_mixed_stage_sound|exact Sound|apply wpi_mixed_stage_progress|exact Progress];assumption. }
    destruct (mixed_pipeline_wce_plan target component) as [[plan recipe]|] eqn:EPlanned.
    { (* the im2col [wgmma] convolution with its fused epilogue *)
      destruct (mixed_pipeline_wce_plan_some _ _ _ _ EPlanned)
        as [[producers Policy] [NoThree [NoTc [NoSg [NoTg [NoTq [NoTqe [NoWp [NoWc [NoWpi Planned]]]]]]]]]].
      rewrite Policy,NoThree,NoTc,NoSg,NoTg,NoTq,NoTqe,NoWp,NoWc,NoWpi,Planned in Check.
      apply Bool.andb_true_iff in Check as [_ Check];apply Bool.andb_true_iff in Check as [_ Check].
      destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress].
      unfold mixed_pipeline_stage_at at 1 3;rewrite WPlanned,CPlanned,IPlanned,EPlanned.
      split;constructor;[apply wce_mixed_stage_sound_split|exact Sound|apply wce_mixed_stage_progress_split|exact Progress];
        assumption. }
    destruct (mixed_pipeline_wcm_plan target component) as [[plan recipe]|] eqn:MPlanned.
    { (* the im2col [wgmma] convolution with its fused channel minimum *)
      destruct (mixed_pipeline_wcm_plan_some _ _ _ _ MPlanned)
        as [[producers Policy] [NoThree [NoTc [NoSg [NoTg [NoTq [NoTqe [NoWp [NoWc [NoWpi [NoWce Planned]]]]]]]]]]].
      rewrite Policy,NoThree,NoTc,NoSg,NoTg,NoTq,NoTqe,NoWp,NoWc,NoWpi,NoWce,Planned in Check.
      apply Bool.andb_true_iff in Check as [_ Check];apply Bool.andb_true_iff in Check as [_ Check].
      destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress].
      unfold mixed_pipeline_stage_at at 1 3;rewrite WPlanned,CPlanned,IPlanned,EPlanned,MPlanned.
      split;constructor;[apply wcm_mixed_stage_sound_split|exact Sound|apply wcm_mixed_stage_progress_split|exact Progress];
        assumption. }
    destruct (mixed_pipeline_wpe_plan target component) as [[plan recipe]|] eqn:PPlanned.
    { (* the pre-split [wgmma] GEMM with its fused epilogue (#1013) *)
      destruct (mixed_pipeline_wpe_plan_some _ _ _ _ PPlanned)
        as [[producers Policy] [NoThree [NoTc [NoSg [NoTg [NoTq [NoTqe [NoWp [NoWc [NoWpi [NoWce [NoWcm Planned]]]]]]]]]]]].
      rewrite Policy,NoThree,NoTc,NoSg,NoTg,NoTq,NoTqe,NoWp,NoWc,NoWpi,NoWce,NoWcm,Planned in Check.
      apply Bool.andb_true_iff in Check as [_ Check];apply Bool.andb_true_iff in Check as [_ Check].
      destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress].
      unfold mixed_pipeline_stage_at at 1 3;rewrite WPlanned,CPlanned,IPlanned,EPlanned,MPlanned,PPlanned.
      split;constructor;[apply wpe_mixed_stage_sound|exact Sound|apply wpe_mixed_stage_progress|exact Progress];assumption. }
    destruct (mixed_pipeline_wci_plan target component) as [[plan recipe]|] eqn:ScatterPlanned.
    { (* the im2col [wgmma] convolution with its guarded phase stores *)
      destruct (mixed_pipeline_wci_plan_some _ _ _ _ ScatterPlanned)
        as [[producers Policy] [NoThree [NoTc [NoSg [NoTg [NoTq [NoTqe [NoWp [NoWc [NoWpi [NoWce [NoWcm [NoWpe Planned]]]]]]]]]]]]].
      rewrite Policy,NoThree,NoTc,NoSg,NoTg,NoTq,NoTqe,NoWp,NoWc,NoWpi,NoWce,NoWcm,NoWpe,Planned in Check.
      apply Bool.andb_true_iff in Check as [_ Check];apply Bool.andb_true_iff in Check as [_ Check].
      destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress].
      unfold mixed_pipeline_stage_at at 1 3;rewrite WPlanned,CPlanned,IPlanned,EPlanned,MPlanned,PPlanned,ScatterPlanned.
      split;constructor;[apply wci_mixed_stage_sound_split|exact Sound|apply wci_mixed_stage_progress_split|exact Progress];
        assumption. }
    destruct (mixed_pipeline_wcmm_plan target component) as [[plan recipe]|] eqn:MomentsPlanned.
    { (* the im2col [wgmma] convolution with its fragment moments (#988) *)
      destruct (mixed_pipeline_wcmm_plan_some _ _ _ _ MomentsPlanned)
        as [[producers Policy] [NoThree [NoTc [NoSg [NoTg [NoTq [NoTqe [NoWp [NoWc [NoWpi [NoWce [NoWcm [NoWpe [NoWci
          Planned]]]]]]]]]]]]]].
      rewrite Policy,NoThree,NoTc,NoSg,NoTg,NoTq,NoTqe,NoWp,NoWc,NoWpi,NoWce,NoWcm,NoWpe,NoWci,Planned in Check.
      apply Bool.andb_true_iff in Check as [_ Check];apply Bool.andb_true_iff in Check as [_ Check].
      destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress].
      unfold mixed_pipeline_stage_at at 1 3;
        rewrite WPlanned,CPlanned,IPlanned,EPlanned,MPlanned,PPlanned,ScatterPlanned,MomentsPlanned.
      split;constructor;[apply wcmm_mixed_stage_sound_split|exact Sound|apply wcmm_mixed_stage_progress_split|exact Progress];
        assumption. }
    destruct (mixed_pipeline_ww_plan target component) as [[plan recipe]|] eqn:WidePlanned.
    { (* the wide single-TF32 [wgmma] GEMM (#598) *)
      destruct (mixed_pipeline_ww_plan_some _ _ _ _ WidePlanned)
        as [[producers Policy] [NoThree [NoTc [NoSg [NoTg [NoTq [NoTqe [NoWp [NoWc [NoWpi [NoWce [NoWcm [NoWpe [NoWci
          [NoWcmm Planned]]]]]]]]]]]]]]].
      rewrite Policy,NoThree,NoTc,NoSg,NoTg,NoTq,NoTqe,NoWp,NoWc,NoWpi,NoWce,NoWcm,NoWpe,NoWci,NoWcmm,Planned in Check.
      apply Bool.andb_true_iff in Check as [_ Check];apply Bool.andb_true_iff in Check as [_ Check].
      destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress].
      unfold mixed_pipeline_stage_at at 1 3;
        rewrite WPlanned,CPlanned,IPlanned,EPlanned,MPlanned,PPlanned,ScatterPlanned,MomentsPlanned,WidePlanned.
      split;constructor;[apply ww_mixed_stage_sound_split|exact Sound|apply ww_mixed_stage_progress_split|exact Progress];
        assumption. }
    destruct (mixed_pipeline_vps_plan target component) as [[plan slice]|] eqn:OwnedPlanned.
    { destruct (mixed_pipeline_vps_plan_declarations _ _ _ _ _ _ OwnedPlanned Check) as [Planned RestCheck].
      destruct (IH _ WConforming WResponds RestPremises RestCheck) as [Sound Progress].
      unfold mixed_pipeline_stage_at at 1 3;
        rewrite WPlanned,CPlanned,IPlanned,EPlanned,MPlanned,PPlanned,ScatterPlanned,MomentsPlanned,WidePlanned,OwnedPlanned.
      split;constructor;[eapply vps_mixed_stage_sound|exact Sound|eapply vps_mixed_stage_progress|exact Progress];
        try eassumption. exact (proj2 (wc_split_profile_admissible _ Admissible)). }
    rewrite (mixed_pipeline_stage_at_none params wnative native target component WPlanned CPlanned IPlanned EPlanned MPlanned PPlanned ScatterPlanned MomentsPlanned WidePlanned OwnedPlanned).
    assert (A100:mixed_pipeline_policy component<>PipelineExactPolicy ->
      a100_mma_tf32_numerical_conformance native /\ mma_tf32_native_responds native).
    { intros NotExact;apply Premises;cbn [existsb];unfold mixed_pipeline_mma_stageb at 1;rewrite WPlanned,CPlanned,IPlanned,EPlanned,MPlanned,PPlanned,ScatterPlanned,MomentsPlanned,WidePlanned,OwnedPlanned.
      destruct (mixed_pipeline_policy component);[contradiction|reflexivity|reflexivity|reflexivity|reflexivity]. }
    unfold mixed_pipeline_wp_plan in WPlanned;unfold mixed_pipeline_wc_plan in CPlanned;
      unfold mixed_pipeline_wpi_plan in IPlanned;unfold mixed_pipeline_wce_plan in EPlanned;unfold mixed_pipeline_wcm_plan in MPlanned;
      unfold mixed_pipeline_wpe_plan in PPlanned;unfold mixed_pipeline_wci_plan in ScatterPlanned;
      unfold mixed_pipeline_wcmm_plan in MomentsPlanned;unfold mixed_pipeline_ww_plan in WidePlanned;
      unfold mixed_pipeline_vps_plan in OwnedPlanned.
    unfold mixed_pipeline_stage_of.
    destruct (mixed_pipeline_policy component) as [|producers|producers premises|producers flags|producers premises grid].
    + destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress].
      split;constructor;[apply exact_mixed_stage_sound|exact Sound|apply exact_mixed_stage_progress|exact Progress].
    + destruct (A100 ltac:(discriminate)) as [Conforming Responds].
      apply Bool.andb_true_iff in Check as [Target Check].
      apply Bool.andb_true_iff in Target as [_ NoThree];apply Bool.negb_true_iff in NoThree.
      rewrite NoThree in WPlanned.
      destruct (tc_pipeline_plan _ _) as [[plan recipe]|] eqn:Planned.
      * apply Bool.andb_true_iff in Check as [_ Check].
        destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress].
        split;constructor;[apply tc_mixed_stage_sound|exact Sound|apply tc_mixed_stage_progress|exact Progress];assumption.
      * destruct (sg_pipeline_plan _ _) as [[plan recipe]|] eqn:SplitPlanned.
        -- apply Bool.andb_true_iff in Check as [_ Check].
           destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress].
           split;constructor;[apply sg_mixed_stage_sound|exact Sound|apply sg_mixed_stage_progress|exact Progress];assumption.
        -- destruct (tg_pipeline_plan _ _) as [[plan recipe]|] eqn:ConvPlanned.
           ++ apply Bool.andb_true_iff in Check as [Producers Check].
              unfold tg_producers_checkb in Producers;apply Bool.andb_true_iff in Producers as [Producers _].
              apply Bool.andb_true_iff in Producers as [NoBias _];apply Bool.negb_true_iff in NoBias.
              destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress].
              split;constructor;[apply tg_mixed_stage_sound|exact Sound|apply tg_mixed_stage_progress|exact Progress];assumption.
           ++ destruct (tq_pipeline_plan _ _) as [[plan recipe]|] eqn:PhasePlanned.
              ** apply Bool.andb_true_iff in Check as [_ Check].
                 destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress].
                 split;constructor;[apply tq_mixed_stage_sound|exact Sound|apply tq_mixed_stage_progress|exact Progress];assumption.
              ** destruct (tqe_pipeline_plan _ _) as [[plan recipe]|] eqn:EpiloguePlanned.
                 --- apply Bool.andb_true_iff in Check as [_ Check].
                     destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress].
                     split;constructor;[apply tqe_mixed_stage_sound|exact Sound|apply tqe_mixed_stage_progress|exact Progress];
                       assumption.
                 --- rewrite NoThree,WPlanned in CPlanned;rewrite NoThree,WPlanned,CPlanned in IPlanned;
                     rewrite NoThree,WPlanned,CPlanned,IPlanned in EPlanned;
                     rewrite NoThree,WPlanned,CPlanned,IPlanned,EPlanned in MPlanned;
                     rewrite NoThree,WPlanned,CPlanned,IPlanned,EPlanned,MPlanned in PPlanned;
                     rewrite NoThree,WPlanned,CPlanned,IPlanned,EPlanned,MPlanned,PPlanned in ScatterPlanned;
                     rewrite NoThree,WPlanned,CPlanned,IPlanned,EPlanned,MPlanned,PPlanned,ScatterPlanned in MomentsPlanned;
                     rewrite NoThree,WPlanned,CPlanned,IPlanned,EPlanned,MPlanned,PPlanned,ScatterPlanned,MomentsPlanned in WidePlanned;
                     rewrite NoThree,WPlanned,CPlanned,IPlanned,EPlanned,MPlanned,PPlanned,ScatterPlanned,MomentsPlanned,WidePlanned in OwnedPlanned;
                     rewrite WPlanned,CPlanned,IPlanned,EPlanned,MPlanned,PPlanned,ScatterPlanned,MomentsPlanned,WidePlanned,OwnedPlanned in Check;
                     discriminate.
    + destruct (A100 ltac:(discriminate)) as [Conforming Responds].
      apply Bool.andb_true_iff in Check as [_ Check].
      destruct (t3_pipeline_requestedb _ _) eqn:ThreeRequested.
      * destruct (t3_pipeline_plan _ _ _) as [[plan recipe]|] eqn:ThreePlanned;[|discriminate].
        apply Bool.andb_true_iff in Check as [Producers Check].
        unfold tg_producers_checkb in Producers;apply Bool.andb_true_iff in Producers as [Producers _].
        apply Bool.andb_true_iff in Producers as [NoBias _];apply Bool.negb_true_iff in NoBias.
        destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress].
        split;constructor;[apply t3_mixed_stage_sound|exact Sound|apply t3_mixed_stage_progress|exact Progress];assumption.
      * destruct (tr_pipeline_plan _ _ _) as [[plan recipe]|] eqn:RowPlanned.
        -- apply Bool.andb_true_iff in Check as [Producers Check].
           unfold tg_producers_checkb in Producers;apply Bool.andb_true_iff in Producers as [Producers _].
           apply Bool.andb_true_iff in Producers as [NoBias _];apply Bool.negb_true_iff in NoBias.
           destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress].
           split;constructor;[apply tr_mixed_stage_sound|exact Sound|apply tr_mixed_stage_progress|exact Progress];assumption.
        -- destruct (tn_pipeline_plan _ _ _) as [[plan recipe]|] eqn:NarrowPlanned.
           ++ apply Bool.andb_true_iff in Check as [Producers Check].
           unfold tg_producers_checkb in Producers;apply Bool.andb_true_iff in Producers as [Producers _].
           apply Bool.andb_true_iff in Producers as [NoBias _];apply Bool.negb_true_iff in NoBias.
           destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress].
           split;constructor;[apply tn_mixed_stage_sound|exact Sound|apply tn_mixed_stage_progress|exact Progress];assumption.
           ++ destruct (tre_pipeline_plan _ _ _) as [[plan recipe]|] eqn:EpiloguePlanned;
           [apply Bool.andb_true_iff in Check as [_ Check];
            destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress];
            split;constructor;[apply tre_mixed_stage_sound|exact Sound|apply tre_mixed_stage_progress|exact Progress];assumption|].
           destruct (tri_pipeline_plan _ _ _) as [[plan recipe]|] eqn:InterleavePlanned;[|destruct (tmf_pipeline_plan _ _ _) as [[plan recipe]|] eqn:MmaPlanned;[|destruct (tmef_pipeline_plan _ _ _) as [[plan recipe]|] eqn:MmaEpiloguePlanned;[|discriminate];apply Bool.andb_true_iff in Check as [_ Check];destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress];split;constructor;[apply tmef_mixed_stage_sound|exact Sound|apply tmef_mixed_stage_progress|exact Progress];assumption];apply Bool.andb_true_iff in Check as [_ Check];destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress];split;constructor;[apply tmf_mixed_stage_sound|exact Sound|apply tmf_mixed_stage_progress|exact Progress];assumption].
           apply Bool.andb_true_iff in Check as [_ Check].
           destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress].
           split;constructor;[apply tri_mixed_stage_sound|exact Sound|apply tri_mixed_stage_progress|exact Progress];assumption.
    + destruct (A100 ltac:(discriminate)) as [Conforming Responds].
      apply Bool.andb_true_iff in Check as [_ Check].
      destruct (tp_pipeline_plan _ _) as [[plan recipe]|] eqn:FlagPlanned;[|discriminate].
      apply Bool.andb_true_iff in Check as [Producers Check];apply Bool.andb_true_iff in Producers as [Flags Producers].
      unfold tg_producers_checkb in Producers;apply Bool.andb_true_iff in Producers as [Producers _].
      apply Bool.andb_true_iff in Producers as [NoBias _];apply Bool.negb_true_iff in NoBias.
      destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress].
      split;constructor;[apply tp_mixed_stage_sound|exact Sound|apply tp_mixed_stage_progress|exact Progress];assumption.
    + destruct (A100 ltac:(discriminate)) as [Conforming Responds].
      apply Bool.andb_true_iff in Check as [_ Check].
      destruct (tmp_pipeline_plan _ _ _ _) as [[plan recipe]|] eqn:PartialsPlanned;[|discriminate].
      apply Bool.andb_true_iff in Check as [_ Check].
      destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress].
      split;constructor;[eapply tmp_mixed_stage_sound|exact Sound|eapply tmp_mixed_stage_progress|exact Progress];eassumption.
Qed.

(** Soundness of the extracted mixed checker with the pre-split [wgmma] stage: the conclusion of
    [source_mixed_pipeline_bound_check_sound] for the stages [mixed_pipeline_stage_at], under the [wgmma] device
    premise at any admissible profile, and under the [mma.sync] premises only when the pipeline has an [mma.sync]
    budget stage. *)
Theorem source_mixed_pipeline_bound_check_sound_at : forall params,wsp_profile_admissible params ->
  forall target components values entries evidence wnative native,
  wgmma_tf32_numerical_conformance params wnative -> wgmma_tf32_native_responds wnative ->
  (existsb (mixed_pipeline_mma_stageb target) components=true ->
    a100_mma_tf32_numerical_conformance native /\ mma_tf32_native_responds native) ->
  source_mixed_pipeline_bound_check target components values entries evidence=true ->
  let stages:=map (mixed_pipeline_stage_at params wnative native target) components in
  exists arguments,source_pipeline_arguments target (map mixed_pipeline_component components) values=Some arguments /\
    source_pipeline_callers target (map mixed_pipeline_component components) arguments entries /\
    (mixed_pipeline_conditions target stages arguments entries ->
      exists memory,mixed_pipeline_outcome target stages arguments entries memory) /\
    (forall memory,mixed_pipeline_conditions target stages arguments entries ->
      mixed_pipeline_outcome target stages arguments entries memory ->
      mixed_pipeline_chain target stages arguments entries memory) /\
    (forall memory,source_pipeline_outcome target true (map mixed_pipeline_component components) arguments entries memory ->
      source_pipeline_outcome target false (map mixed_pipeline_component components) arguments entries memory).
Proof.
  intros params Admissible target components values entries evidence wnative native WConforming WResponds Premises Check stages.
  pose proof (source_mixed_pipeline_bound_check_exact _ _ _ _ _ Check) as Exact.
  unfold source_mixed_pipeline_bound_check in Check;apply Bool.andb_true_iff in Check as [Check _].
  apply Bool.andb_true_iff in Check as [_ Declarations].
  destruct (mixed_pipeline_declarations_sound_at params Admissible wnative native _ _ _ WConforming WResponds Premises Declarations)
    as [Sound Progress].
  destruct (source_pipeline_bound_check_sound _ _ _ _ _ Exact) as [arguments [Arguments [Callers [_ Candidate]]]].
  assert (StageCallers:source_pipeline_callers target (mixed_components target stages) arguments entries)
    by (unfold stages;rewrite mixed_pipeline_stage_at_components;exact Callers).
  exists arguments;split;[exact Arguments|split;[exact Callers|split;[|split;[|exact Candidate]]]].
  - intros Conditions;apply mixed_pipeline_complete;assumption.
  - intros memory Conditions Outcome;apply mixed_pipeline_chained;assumption.
Qed.
(** The instance at the documented-derived H100 parameters. *)
Theorem source_mixed_pipeline_bound_check_sound_documented : forall target components values entries evidence wnative native,
  h100_wgmma_tf32_documented_conformance wnative -> h100_wgmma_tf32_native_responds wnative ->
  (existsb (mixed_pipeline_mma_stageb target) components=true ->
    a100_mma_tf32_numerical_conformance native /\ mma_tf32_native_responds native) ->
  source_mixed_pipeline_bound_check target components values entries evidence=true ->
  let stages:=map (mixed_pipeline_stage_at wgmma_tf32_documented_parameters wnative native target) components in
  exists arguments,source_pipeline_arguments target (map mixed_pipeline_component components) values=Some arguments /\
    source_pipeline_callers target (map mixed_pipeline_component components) arguments entries /\
    (mixed_pipeline_conditions target stages arguments entries ->
      exists memory,mixed_pipeline_outcome target stages arguments entries memory) /\
    (forall memory,mixed_pipeline_conditions target stages arguments entries ->
      mixed_pipeline_outcome target stages arguments entries memory ->
      mixed_pipeline_chain target stages arguments entries memory) /\
    (forall memory,source_pipeline_outcome target true (map mixed_pipeline_component components) arguments entries memory ->
      source_pipeline_outcome target false (map mixed_pipeline_component components) arguments entries memory).
Proof. exact (source_mixed_pipeline_bound_check_sound_at _ wgmma_documented_split_admissible). Qed.

(** ** The mixed checker at a TF32 [mma.sync] profile (#577, #798).
    [mixed_pipeline_stage_of_at params native] declares every [mma.sync] budget stage (the Conv1d, split-TF32 GEMM,
    convolution, row-run, narrow-window, phase, phase-epilogue and three-component split convolution stages) by its
    relation over the profile budget of [params], and [mixed_pipeline_stage_profile mparams params wnative native]
    adds the pre-split [wgmma] stage at the [wgmma] profile [params], as [mixed_pipeline_stage_at] does. At the A100
    envelope every stage of [mixed_pipeline_stage_of_at] is convertible to the stage of [mixed_pipeline_stage_of].
    The [mma.sync] premises at [mparams] are hypotheses, needed only when the pipeline has an [mma.sync] budget
    stage; no axiom is introduced. *)
Definition mixed_pipeline_stage_of_at params native target (component:source_mixed_pipeline_component target) :
    mixed_pipeline_stage target :=
  match mixed_pipeline_policy component with
  | PipelineExactPolicy=>exact_mixed_stage target (mixed_pipeline_component component)
  | PipelineTf32Policy _=>match tc_pipeline_plan target (mixed_pipeline_component component) with
    | Some (plan,recipe)=>tc_mixed_stage_at params native target (mixed_pipeline_component component) plan recipe
    | None=>match sg_pipeline_plan target (mixed_pipeline_component component) with
      | Some (plan,recipe)=>sg_mixed_stage_at params native target (mixed_pipeline_component component) plan recipe
      | None=>match tg_pipeline_plan target (mixed_pipeline_component component) with
        | Some (plan,recipe)=>tg_mixed_stage_at params native target (mixed_pipeline_component component) plan recipe
        | None=>match tq_pipeline_plan target (mixed_pipeline_component component) with
          | Some (plan,recipe)=>tq_mixed_stage_at params native target (mixed_pipeline_component component) plan recipe
          | None=>match tqe_pipeline_plan target (mixed_pipeline_component component) with
            | Some (plan,recipe)=>tqe_mixed_stage_at params native target (mixed_pipeline_component component) plan recipe
            | None=>exact_mixed_stage target (mixed_pipeline_component component) end end end end end
  | PipelineTf32PremisedPolicy _ premises=>if t3_pipeline_requestedb target (mixed_pipeline_component component) then
    match t3_pipeline_plan target (mixed_pipeline_component component) premises with
    | Some (plan,recipe)=>t3_mixed_stage_at params native target (mixed_pipeline_component component) premises plan recipe
    | None=>exact_mixed_stage target (mixed_pipeline_component component) end
    else match tr_pipeline_plan target (mixed_pipeline_component component) premises with
    | Some (plan,recipe)=>tr_mixed_stage_at params native target (mixed_pipeline_component component) premises plan recipe
    | None=>match tn_pipeline_plan target (mixed_pipeline_component component) premises with
      | Some (plan,recipe)=>tn_mixed_stage_at params native target (mixed_pipeline_component component) premises plan recipe
      | None=>match tre_pipeline_plan target (mixed_pipeline_component component) premises with
        | Some (plan,recipe)=>tre_mixed_stage_at params native target (mixed_pipeline_component component) premises plan recipe
        | None=>match tri_pipeline_plan target (mixed_pipeline_component component) premises with
          | Some (plan,recipe)=>tri_mixed_stage_at params native target (mixed_pipeline_component component) premises plan recipe
          | None=>match tmf_pipeline_plan target (mixed_pipeline_component component) premises with
            | Some (plan,recipe)=>tmf_mixed_stage_at params native target (mixed_pipeline_component component) premises plan recipe
            | None=>match tmef_pipeline_plan target (mixed_pipeline_component component) premises with
              | Some (plan,recipe)=>tmef_mixed_stage_at params native target (mixed_pipeline_component component) premises plan recipe
              | None=>exact_mixed_stage target (mixed_pipeline_component component) end end end end end end
  | PipelineTf32FlaggedPolicy _ flags=>match tp_pipeline_plan target (mixed_pipeline_component component) with
    | Some (plan,recipe)=>tp_mixed_stage_at params native target (mixed_pipeline_component component) flags plan recipe
    | None=>exact_mixed_stage target (mixed_pipeline_component component) end
  | PipelineTf32PartialsPolicy _ premises grid=>match tmp_pipeline_plan target (mixed_pipeline_component component) premises grid with
    | Some (plan,recipe)=>tmp_mixed_stage_at params native target (mixed_pipeline_component component) premises plan recipe
    | None=>exact_mixed_stage target (mixed_pipeline_component component) end end.
Lemma mixed_pipeline_stage_of_at_components : forall params native target components,
  mixed_components target (map (mixed_pipeline_stage_of_at params native target) components)=
  map mixed_pipeline_component components.
Proof.
  intros params native target components;unfold mixed_components;rewrite map_map;apply map_ext;intros component.
  unfold mixed_pipeline_stage_of_at;destruct (mixed_pipeline_policy component) as [| |producers premises|producers flags|producers premises grid];[reflexivity| | | |].
  - destruct (tc_pipeline_plan _ _) as [[plan recipe]|];[reflexivity|].
    destruct (sg_pipeline_plan _ _) as [[plan recipe]|];[reflexivity|].
    destruct (tg_pipeline_plan _ _) as [[plan recipe]|];[reflexivity|].
    destruct (tq_pipeline_plan _ _) as [[plan recipe]|];[reflexivity|].
    destruct (tqe_pipeline_plan _ _) as [[plan recipe]|];reflexivity.
  - destruct (t3_pipeline_requestedb _ _).
    + destruct (t3_pipeline_plan _ _ _) as [[plan recipe]|];reflexivity.
    + destruct (tr_pipeline_plan _ _ _) as [[plan recipe]|];[reflexivity|].
    destruct (tn_pipeline_plan _ _ _) as [[plan recipe]|];[reflexivity|].
    destruct (tre_pipeline_plan _ _ _) as [[plan recipe]|];[reflexivity|].
    destruct (tri_pipeline_plan _ _ _) as [[plan recipe]|];[reflexivity|].
    destruct (tmf_pipeline_plan _ _ _) as [[plan recipe]|];[reflexivity|].
    destruct (tmef_pipeline_plan _ _ _) as [[plan recipe]|];reflexivity.
  - destruct (tp_pipeline_plan _ _) as [[plan recipe]|];reflexivity.
  - destruct (tmp_pipeline_plan _ _ _ _) as [[plan recipe]|];reflexivity.
Qed.

Definition mixed_pipeline_stage_profile mparams params wnative native target
    (component:source_mixed_pipeline_component target) : mixed_pipeline_stage target :=
  match mixed_pipeline_wp_plan target component with
  | Some (plan,recipe)=>wp_mixed_stage params wnative target (mixed_pipeline_component component) plan recipe
  | None=>match mixed_pipeline_wc_plan target component with
    | Some (plan,recipe)=>wc_mixed_stage params wnative target (mixed_pipeline_component component) plan recipe
    | None=>match mixed_pipeline_wpi_plan target component with
      | Some (plan,recipe)=>wpi_mixed_stage params wnative target (mixed_pipeline_component component) plan recipe
      | None=>match mixed_pipeline_wce_plan target component with
        | Some (plan,recipe)=>wce_mixed_stage params wnative target (mixed_pipeline_component component) plan recipe
        | None=>match mixed_pipeline_wcm_plan target component with
          | Some (plan,r)=>wcm_mixed_stage params wnative target (mixed_pipeline_component component) plan r
          | None=>match mixed_pipeline_wpe_plan target component with
            | Some (plan,recipe)=>wpe_mixed_stage params wnative target (mixed_pipeline_component component) plan recipe
            | None=>match mixed_pipeline_wci_plan target component with
              | Some (plan,r)=>wci_mixed_stage params wnative target (mixed_pipeline_component component) plan r
              | None=>match mixed_pipeline_wcmm_plan target component with
                | Some (plan,r)=>wcmm_mixed_stage params wnative target (mixed_pipeline_component component) plan r
                | None=>match mixed_pipeline_ww_plan target component with
                  | Some (plan,recipe)=>ww_mixed_stage params wnative target (mixed_pipeline_component component) plan recipe
                  | None=>match mixed_pipeline_vps_plan target component with
                    | Some (plan,slice)=>vps_mixed_stage params wnative target (mixed_pipeline_component component) plan slice
                    | None=>mixed_pipeline_stage_of_at mparams native target component end end end end end end end end end end.
Lemma mixed_pipeline_stage_profile_components : forall mparams params wnative native target components,
  mixed_components target (map (mixed_pipeline_stage_profile mparams params wnative native target) components)=
  map mixed_pipeline_component components.
Proof.
  intros mparams params wnative native target components;unfold mixed_components;rewrite map_map;apply map_ext;
    intros component.
  unfold mixed_pipeline_stage_profile;destruct (mixed_pipeline_wp_plan target component) as [[plan recipe]|];
    [reflexivity|].
  destruct (mixed_pipeline_wc_plan target component) as [[plan recipe]|];[reflexivity|].
  destruct (mixed_pipeline_wpi_plan target component) as [[plan recipe]|];[reflexivity|].
  destruct (mixed_pipeline_wce_plan target component) as [[plan recipe]|];[reflexivity|].
  destruct (mixed_pipeline_wcm_plan target component) as [[plan recipe]|];[reflexivity|].
  destruct (mixed_pipeline_wpe_plan target component) as [[plan recipe]|];[reflexivity|].
  destruct (mixed_pipeline_wci_plan target component) as [[plan recipe]|];[reflexivity|].
  destruct (mixed_pipeline_wcmm_plan target component) as [[plan recipe]|];[reflexivity|].
  destruct (mixed_pipeline_ww_plan target component) as [[plan recipe]|];[reflexivity|].
  destruct (mixed_pipeline_vps_plan target component) as [[plan slice]|];[reflexivity|].
  pose proof (mixed_pipeline_stage_of_at_components mparams native target [component]) as One.
  cbn [mixed_components map] in One;injection One as One;exact One.
Qed.

Lemma mixed_pipeline_declarations_sound_profile : forall mparams,tc_profile_admissible mparams ->
  sg_profile_admissible mparams -> tmf_profile_admissible mparams -> forall params,wsp_profile_admissible params ->
  forall wnative native target components earlier,
  wgmma_tf32_numerical_conformance params wnative -> wgmma_tf32_native_responds wnative ->
  (existsb (mixed_pipeline_mma_stageb target) components=true ->
    mma_tf32_numerical_conformance mparams native /\ mma_tf32_native_responds_at mparams native) ->
  mixed_pipeline_declarations_checkb target earlier components=true ->
  Forall (mixed_stage_sound target) (map (mixed_pipeline_stage_profile mparams params wnative native target) components) /\
  Forall (mixed_stage_progress target) (map (mixed_pipeline_stage_profile mparams params wnative native target) components).
Proof.
  intros mparams TcAdmissible SgAdmissible TmfAdmissible params Admissible wnative native target components;
    induction components as [|component rest IH];intros earlier WConforming WResponds Premises Check;[split;constructor|].
  assert (RestPremises:existsb (mixed_pipeline_mma_stageb target) rest=true ->
    mma_tf32_numerical_conformance mparams native /\ mma_tf32_native_responds_at mparams native).
  { intros Rest;apply Premises;cbn [existsb];rewrite Rest;apply Bool.orb_true_r. }
  cbn [mixed_pipeline_declarations_checkb] in Check;cbn [map].
  destruct (mixed_pipeline_wp_plan target component) as [[plan recipe]|] eqn:WPlanned.
  - (* the pre-split stage *)
    destruct (mixed_pipeline_wp_plan_some _ _ _ _ WPlanned)
      as [[producers Policy] [NoThree [NoTc [NoSg [NoTg [NoTq [NoTqe Planned]]]]]]].
    rewrite Policy,NoThree,NoTc,NoSg,NoTg,NoTq,NoTqe,Planned in Check.
    apply Bool.andb_true_iff in Check as [_ Check];apply Bool.andb_true_iff in Check as [_ Check].
    destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress].
    unfold mixed_pipeline_stage_profile at 1 3;rewrite WPlanned.
    split;constructor;[apply wp_mixed_stage_sound|exact Sound|apply wp_mixed_stage_progress|exact Progress];assumption.
  - destruct (mixed_pipeline_wc_plan target component) as [[plan recipe]|] eqn:CPlanned.
    { (* the [wgmma] convolution stage *)
      destruct (mixed_pipeline_wc_plan_some _ _ _ _ CPlanned)
        as [[producers Policy] [NoThree [NoTc [NoSg [NoTg [NoTq [NoTqe [NoWp Planned]]]]]]]].
      rewrite Policy,NoThree,NoTc,NoSg,NoTg,NoTq,NoTqe,NoWp,Planned in Check.
      apply Bool.andb_true_iff in Check as [_ Check];apply Bool.andb_true_iff in Check as [Producers Check].
      unfold tg_producers_checkb in Producers;apply Bool.andb_true_iff in Producers as [Producers _].
      apply Bool.andb_true_iff in Producers as [NoBias _];apply Bool.negb_true_iff in NoBias.
      destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress].
      unfold mixed_pipeline_stage_profile at 1 3;rewrite WPlanned,CPlanned.
      split;constructor;[apply wc_mixed_stage_sound_split|exact Sound|apply wc_mixed_stage_progress_split|exact Progress];
        assumption. }
    destruct (mixed_pipeline_wpi_plan target component) as [[plan recipe]|] eqn:IPlanned.
    { (* the in-kernel pre-split stage *)
      destruct (mixed_pipeline_wpi_plan_some _ _ _ _ IPlanned)
        as [[producers Policy] [NoThree [NoTc [NoSg [NoTg [NoTq [NoTqe [NoWp [NoWc Planned]]]]]]]]].
      rewrite Policy,NoThree,NoTc,NoSg,NoTg,NoTq,NoTqe,NoWp,NoWc,Planned in Check.
      apply Bool.andb_true_iff in Check as [_ Check];apply Bool.andb_true_iff in Check as [_ Check].
      destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress].
      unfold mixed_pipeline_stage_profile at 1 3;rewrite WPlanned,CPlanned,IPlanned.
      split;constructor;[apply wpi_mixed_stage_sound|exact Sound|apply wpi_mixed_stage_progress|exact Progress];assumption. }
    destruct (mixed_pipeline_wce_plan target component) as [[plan recipe]|] eqn:EPlanned.
    { (* the im2col [wgmma] convolution with its fused epilogue *)
      destruct (mixed_pipeline_wce_plan_some _ _ _ _ EPlanned)
        as [[producers Policy] [NoThree [NoTc [NoSg [NoTg [NoTq [NoTqe [NoWp [NoWc [NoWpi Planned]]]]]]]]]].
      rewrite Policy,NoThree,NoTc,NoSg,NoTg,NoTq,NoTqe,NoWp,NoWc,NoWpi,Planned in Check.
      apply Bool.andb_true_iff in Check as [_ Check];apply Bool.andb_true_iff in Check as [_ Check].
      destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress].
      unfold mixed_pipeline_stage_profile at 1 3;rewrite WPlanned,CPlanned,IPlanned,EPlanned.
      split;constructor;[apply wce_mixed_stage_sound_split|exact Sound|apply wce_mixed_stage_progress_split|exact Progress];
        assumption. }
    destruct (mixed_pipeline_wcm_plan target component) as [[plan recipe]|] eqn:MPlanned.
    { (* the im2col [wgmma] convolution with its fused channel minimum *)
      destruct (mixed_pipeline_wcm_plan_some _ _ _ _ MPlanned)
        as [[producers Policy] [NoThree [NoTc [NoSg [NoTg [NoTq [NoTqe [NoWp [NoWc [NoWpi [NoWce Planned]]]]]]]]]]].
      rewrite Policy,NoThree,NoTc,NoSg,NoTg,NoTq,NoTqe,NoWp,NoWc,NoWpi,NoWce,Planned in Check.
      apply Bool.andb_true_iff in Check as [_ Check];apply Bool.andb_true_iff in Check as [_ Check].
      destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress].
      unfold mixed_pipeline_stage_profile at 1 3;rewrite WPlanned,CPlanned,IPlanned,EPlanned,MPlanned.
      split;constructor;[apply wcm_mixed_stage_sound_split|exact Sound|apply wcm_mixed_stage_progress_split|exact Progress];
        assumption. }
    destruct (mixed_pipeline_wpe_plan target component) as [[plan recipe]|] eqn:PPlanned.
    { (* the pre-split [wgmma] GEMM with its fused epilogue (#1013) *)
      destruct (mixed_pipeline_wpe_plan_some _ _ _ _ PPlanned)
        as [[producers Policy] [NoThree [NoTc [NoSg [NoTg [NoTq [NoTqe [NoWp [NoWc [NoWpi [NoWce [NoWcm Planned]]]]]]]]]]]].
      rewrite Policy,NoThree,NoTc,NoSg,NoTg,NoTq,NoTqe,NoWp,NoWc,NoWpi,NoWce,NoWcm,Planned in Check.
      apply Bool.andb_true_iff in Check as [_ Check];apply Bool.andb_true_iff in Check as [_ Check].
      destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress].
      unfold mixed_pipeline_stage_profile at 1 3;rewrite WPlanned,CPlanned,IPlanned,EPlanned,MPlanned,PPlanned.
      split;constructor;[apply wpe_mixed_stage_sound|exact Sound|apply wpe_mixed_stage_progress|exact Progress];assumption. }
    destruct (mixed_pipeline_wci_plan target component) as [[plan recipe]|] eqn:ScatterPlanned.
    { (* the im2col [wgmma] convolution with its guarded phase stores *)
      destruct (mixed_pipeline_wci_plan_some _ _ _ _ ScatterPlanned)
        as [[producers Policy] [NoThree [NoTc [NoSg [NoTg [NoTq [NoTqe [NoWp [NoWc [NoWpi [NoWce [NoWcm [NoWpe Planned]]]]]]]]]]]]].
      rewrite Policy,NoThree,NoTc,NoSg,NoTg,NoTq,NoTqe,NoWp,NoWc,NoWpi,NoWce,NoWcm,NoWpe,Planned in Check.
      apply Bool.andb_true_iff in Check as [_ Check];apply Bool.andb_true_iff in Check as [_ Check].
      destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress].
      unfold mixed_pipeline_stage_profile at 1 3;rewrite WPlanned,CPlanned,IPlanned,EPlanned,MPlanned,PPlanned,ScatterPlanned.
      split;constructor;[apply wci_mixed_stage_sound_split|exact Sound|apply wci_mixed_stage_progress_split|exact Progress];
        assumption. }
    destruct (mixed_pipeline_wcmm_plan target component) as [[plan recipe]|] eqn:MomentsPlanned.
    { (* the im2col [wgmma] convolution with its fragment moments (#988) *)
      destruct (mixed_pipeline_wcmm_plan_some _ _ _ _ MomentsPlanned)
        as [[producers Policy] [NoThree [NoTc [NoSg [NoTg [NoTq [NoTqe [NoWp [NoWc [NoWpi [NoWce [NoWcm [NoWpe [NoWci
          Planned]]]]]]]]]]]]]].
      rewrite Policy,NoThree,NoTc,NoSg,NoTg,NoTq,NoTqe,NoWp,NoWc,NoWpi,NoWce,NoWcm,NoWpe,NoWci,Planned in Check.
      apply Bool.andb_true_iff in Check as [_ Check];apply Bool.andb_true_iff in Check as [_ Check].
      destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress].
      unfold mixed_pipeline_stage_profile at 1 3;
        rewrite WPlanned,CPlanned,IPlanned,EPlanned,MPlanned,PPlanned,ScatterPlanned,MomentsPlanned.
      split;constructor;[apply wcmm_mixed_stage_sound_split|exact Sound|apply wcmm_mixed_stage_progress_split|exact Progress];
        assumption. }
    destruct (mixed_pipeline_ww_plan target component) as [[plan recipe]|] eqn:WidePlanned.
    { (* the wide single-TF32 [wgmma] GEMM (#598) *)
      destruct (mixed_pipeline_ww_plan_some _ _ _ _ WidePlanned)
        as [[producers Policy] [NoThree [NoTc [NoSg [NoTg [NoTq [NoTqe [NoWp [NoWc [NoWpi [NoWce [NoWcm [NoWpe [NoWci
          [NoWcmm Planned]]]]]]]]]]]]]]].
      rewrite Policy,NoThree,NoTc,NoSg,NoTg,NoTq,NoTqe,NoWp,NoWc,NoWpi,NoWce,NoWcm,NoWpe,NoWci,NoWcmm,Planned in Check.
      apply Bool.andb_true_iff in Check as [_ Check];apply Bool.andb_true_iff in Check as [_ Check].
      destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress].
      unfold mixed_pipeline_stage_profile at 1 3;
        rewrite WPlanned,CPlanned,IPlanned,EPlanned,MPlanned,PPlanned,ScatterPlanned,MomentsPlanned,WidePlanned.
      split;constructor;[apply ww_mixed_stage_sound_split|exact Sound|apply ww_mixed_stage_progress_split|exact Progress];
        assumption. }
    destruct (mixed_pipeline_vps_plan target component) as [[plan slice]|] eqn:OwnedPlanned.
    { destruct (mixed_pipeline_vps_plan_declarations _ _ _ _ _ _ OwnedPlanned Check) as [Planned RestCheck].
      destruct (IH _ WConforming WResponds RestPremises RestCheck) as [Sound Progress].
      unfold mixed_pipeline_stage_profile at 1 3;
        rewrite WPlanned,CPlanned,IPlanned,EPlanned,MPlanned,PPlanned,ScatterPlanned,MomentsPlanned,WidePlanned,OwnedPlanned.
      split;constructor;[eapply vps_mixed_stage_sound|exact Sound|eapply vps_mixed_stage_progress|exact Progress];
        try eassumption. exact (proj2 (wc_split_profile_admissible _ Admissible)). }
    unfold mixed_pipeline_stage_profile at 1 3;rewrite WPlanned,CPlanned,IPlanned,EPlanned,MPlanned,PPlanned,ScatterPlanned,MomentsPlanned,WidePlanned,OwnedPlanned.
    assert (Profile:mixed_pipeline_policy component<>PipelineExactPolicy ->
      mma_tf32_numerical_conformance mparams native /\ mma_tf32_native_responds_at mparams native).
    { intros NotExact;apply Premises;cbn [existsb];unfold mixed_pipeline_mma_stageb at 1;rewrite WPlanned,CPlanned,IPlanned,EPlanned,MPlanned,PPlanned,ScatterPlanned,MomentsPlanned,WidePlanned,OwnedPlanned.
      destruct (mixed_pipeline_policy component);[contradiction|reflexivity|reflexivity|reflexivity|reflexivity]. }
    unfold mixed_pipeline_wp_plan in WPlanned;unfold mixed_pipeline_wc_plan in CPlanned;
      unfold mixed_pipeline_wpi_plan in IPlanned;unfold mixed_pipeline_wce_plan in EPlanned;unfold mixed_pipeline_wcm_plan in MPlanned;
      unfold mixed_pipeline_wpe_plan in PPlanned;unfold mixed_pipeline_wci_plan in ScatterPlanned;
      unfold mixed_pipeline_wcmm_plan in MomentsPlanned;unfold mixed_pipeline_ww_plan in WidePlanned;
      unfold mixed_pipeline_vps_plan in OwnedPlanned.
    unfold mixed_pipeline_stage_of_at.
    destruct (mixed_pipeline_policy component) as [|producers|producers premises|producers flags|producers premises grid] eqn:Policy.
    + destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress].
      split;constructor;[apply exact_mixed_stage_sound|exact Sound|apply exact_mixed_stage_progress|exact Progress].
    + destruct (Profile ltac:(discriminate)) as [Conforming Responds].
      apply Bool.andb_true_iff in Check as [Target Check].
      apply Bool.andb_true_iff in Target as [_ NoThree];apply Bool.negb_true_iff in NoThree.
      rewrite NoThree in WPlanned.
      destruct (tc_pipeline_plan _ _) as [[plan recipe]|] eqn:Planned.
      * apply Bool.andb_true_iff in Check as [_ Check].
        destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress].
        split;constructor;[apply tc_mixed_stage_sound_at|exact Sound|apply tc_mixed_stage_progress_at|exact Progress];
          assumption.
      * destruct (sg_pipeline_plan _ _) as [[plan recipe]|] eqn:SplitPlanned.
        -- apply Bool.andb_true_iff in Check as [_ Check].
           destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress].
           split;constructor;[apply sg_mixed_stage_sound_at|exact Sound|apply sg_mixed_stage_progress_at|exact Progress];
             assumption.
        -- destruct (tg_pipeline_plan _ _) as [[plan recipe]|] eqn:ConvPlanned.
           ++ apply Bool.andb_true_iff in Check as [Producers Check].
              unfold tg_producers_checkb in Producers;apply Bool.andb_true_iff in Producers as [Producers _].
              apply Bool.andb_true_iff in Producers as [NoBias _];apply Bool.negb_true_iff in NoBias.
              destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress].
              split;constructor;[apply tg_mixed_stage_sound_at|exact Sound|apply tg_mixed_stage_progress_at|exact Progress];
                assumption.
           ++ destruct (tq_pipeline_plan _ _) as [[plan recipe]|] eqn:PhasePlanned.
              ** apply Bool.andb_true_iff in Check as [_ Check].
                 destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress].
                 split;constructor;[apply tq_mixed_stage_sound_at|exact Sound|apply tq_mixed_stage_progress_at|exact Progress];
                   assumption.
              ** destruct (tqe_pipeline_plan _ _) as [[plan recipe]|] eqn:EpiloguePlanned.
                 --- apply Bool.andb_true_iff in Check as [_ Check].
                     destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress].
                     split;constructor;[apply tqe_mixed_stage_sound_at|exact Sound|apply tqe_mixed_stage_progress_at|
                       exact Progress];assumption.
                 --- rewrite NoThree,WPlanned in CPlanned;rewrite NoThree,WPlanned,CPlanned in IPlanned;
                     rewrite NoThree,WPlanned,CPlanned,IPlanned in EPlanned;
                     rewrite NoThree,WPlanned,CPlanned,IPlanned,EPlanned in MPlanned;
                     rewrite NoThree,WPlanned,CPlanned,IPlanned,EPlanned,MPlanned in PPlanned;
                     rewrite NoThree,WPlanned,CPlanned,IPlanned,EPlanned,MPlanned,PPlanned in ScatterPlanned;
                     rewrite NoThree,WPlanned,CPlanned,IPlanned,EPlanned,MPlanned,PPlanned,ScatterPlanned in MomentsPlanned;
                     rewrite NoThree,WPlanned,CPlanned,IPlanned,EPlanned,MPlanned,PPlanned,ScatterPlanned,MomentsPlanned in WidePlanned;
                     rewrite NoThree,WPlanned,CPlanned,IPlanned,EPlanned,MPlanned,PPlanned,ScatterPlanned,MomentsPlanned,WidePlanned in OwnedPlanned;
                     rewrite WPlanned,CPlanned,IPlanned,EPlanned,MPlanned,PPlanned,ScatterPlanned,MomentsPlanned,WidePlanned,OwnedPlanned in Check;
                     discriminate.
    + destruct (Profile ltac:(discriminate)) as [Conforming Responds].
      apply Bool.andb_true_iff in Check as [_ Check].
      destruct (t3_pipeline_requestedb _ _) eqn:ThreeRequested.
      * destruct (t3_pipeline_plan _ _ _) as [[plan recipe]|] eqn:ThreePlanned;[|discriminate].
        apply Bool.andb_true_iff in Check as [Producers Check].
        unfold tg_producers_checkb in Producers;apply Bool.andb_true_iff in Producers as [Producers _].
        apply Bool.andb_true_iff in Producers as [NoBias _];apply Bool.negb_true_iff in NoBias.
        destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress].
        split;constructor;[apply t3_mixed_stage_sound_at|exact Sound|apply t3_mixed_stage_progress_at|exact Progress];
          assumption.
      * destruct (tr_pipeline_plan _ _ _) as [[plan recipe]|] eqn:RowPlanned.
        -- apply Bool.andb_true_iff in Check as [Producers Check].
           unfold tg_producers_checkb in Producers;apply Bool.andb_true_iff in Producers as [Producers _].
           apply Bool.andb_true_iff in Producers as [NoBias _];apply Bool.negb_true_iff in NoBias.
           destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress].
           split;constructor;[apply tr_mixed_stage_sound_at|exact Sound|apply tr_mixed_stage_progress_at|exact Progress];
             assumption.
        -- destruct (tn_pipeline_plan _ _ _) as [[plan recipe]|] eqn:NarrowPlanned.
           ++ apply Bool.andb_true_iff in Check as [Producers Check].
           unfold tg_producers_checkb in Producers;apply Bool.andb_true_iff in Producers as [Producers _].
           apply Bool.andb_true_iff in Producers as [NoBias _];apply Bool.negb_true_iff in NoBias.
           destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress].
           split;constructor;[apply tn_mixed_stage_sound_at|exact Sound|apply tn_mixed_stage_progress_at|exact Progress];
             assumption.
           ++ destruct (tre_pipeline_plan _ _ _) as [[plan recipe]|] eqn:EpiloguePlanned;
           [apply Bool.andb_true_iff in Check as [_ Check];
            destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress];
            split;constructor;[apply tre_mixed_stage_sound_at|exact Sound|apply tre_mixed_stage_progress_at|exact Progress];
              assumption|].
           destruct (tri_pipeline_plan _ _ _) as [[plan recipe]|] eqn:InterleavePlanned;[|destruct (tmf_pipeline_plan _ _ _) as [[plan recipe]|] eqn:MmaPlanned;[|destruct (tmef_pipeline_plan _ _ _) as [[plan recipe]|] eqn:MmaEpiloguePlanned;[|discriminate];apply Bool.andb_true_iff in Check as [_ Check];destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress];split;constructor;[apply tmef_mixed_stage_sound_at|exact Sound|apply tmef_mixed_stage_progress_at|exact Progress];assumption];apply Bool.andb_true_iff in Check as [_ Check];destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress];split;constructor;[apply tmf_mixed_stage_sound_at|exact Sound|apply tmf_mixed_stage_progress_at|exact Progress];assumption].
           apply Bool.andb_true_iff in Check as [_ Check].
           destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress].
           split;constructor;[apply tri_mixed_stage_sound_at|exact Sound|apply tri_mixed_stage_progress_at|exact Progress];
             assumption.
    + destruct (Profile ltac:(discriminate)) as [Conforming Responds].
      apply Bool.andb_true_iff in Check as [_ Check].
      destruct (tp_pipeline_plan _ _) as [[plan recipe]|] eqn:FlagPlanned;[|discriminate].
      apply Bool.andb_true_iff in Check as [Producers Check];apply Bool.andb_true_iff in Producers as [Flags Producers].
      unfold tg_producers_checkb in Producers;apply Bool.andb_true_iff in Producers as [Producers _].
      apply Bool.andb_true_iff in Producers as [NoBias _];apply Bool.negb_true_iff in NoBias.
      destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress].
      split;constructor;[apply tp_mixed_stage_sound_at|exact Sound|apply tp_mixed_stage_progress_at|exact Progress];assumption.
    + destruct (Profile ltac:(discriminate)) as [Conforming Responds].
      apply Bool.andb_true_iff in Check as [_ Check].
      destruct (tmp_pipeline_plan _ _ _ _) as [[plan recipe]|] eqn:PartialsPlanned;[|discriminate].
      apply Bool.andb_true_iff in Check as [_ Check].
      destruct (IH _ WConforming WResponds RestPremises Check) as [Sound Progress].
      split;constructor;[eapply tmp_mixed_stage_sound_at|exact Sound|eapply tmp_mixed_stage_progress_at|exact Progress];eassumption.
Qed.

(** Soundness of the extracted mixed checker at a TF32 [mma.sync] profile [mparams] and a [wgmma] profile [params]:
    the conclusion of [source_mixed_pipeline_bound_check_sound] for the stages [mixed_pipeline_stage_profile], for
    every pipeline, under the [wgmma] premise at [params] and,
    when the pipeline has an [mma.sync] budget stage, the [mma.sync] premises at [mparams]. *)
Theorem source_mixed_pipeline_bound_check_sound_profile : forall mparams,tc_profile_admissible mparams ->
  sg_profile_admissible mparams -> tmf_profile_admissible mparams -> forall params,wsp_profile_admissible params ->
  forall target components values entries evidence wnative native,
  wgmma_tf32_numerical_conformance params wnative -> wgmma_tf32_native_responds wnative ->
  (existsb (mixed_pipeline_mma_stageb target) components=true ->
    mma_tf32_numerical_conformance mparams native /\ mma_tf32_native_responds_at mparams native) ->
  source_mixed_pipeline_bound_check target components values entries evidence=true ->
  let stages:=map (mixed_pipeline_stage_profile mparams params wnative native target) components in
  exists arguments,source_pipeline_arguments target (map mixed_pipeline_component components) values=Some arguments /\
    source_pipeline_callers target (map mixed_pipeline_component components) arguments entries /\
    (mixed_pipeline_conditions target stages arguments entries ->
      exists memory,mixed_pipeline_outcome target stages arguments entries memory) /\
    (forall memory,mixed_pipeline_conditions target stages arguments entries ->
      mixed_pipeline_outcome target stages arguments entries memory ->
      mixed_pipeline_chain target stages arguments entries memory) /\
    (forall memory,source_pipeline_outcome target true (map mixed_pipeline_component components) arguments entries memory ->
      source_pipeline_outcome target false (map mixed_pipeline_component components) arguments entries memory).
Proof.
  intros mparams TcAdmissible SgAdmissible TmfAdmissible params Admissible target components values entries evidence wnative native
    WConforming WResponds Premises Check stages.
  pose proof (source_mixed_pipeline_bound_check_exact _ _ _ _ _ Check) as Exact.
  unfold source_mixed_pipeline_bound_check in Check;apply Bool.andb_true_iff in Check as [Check _].
  apply Bool.andb_true_iff in Check as [_ Declarations].
  destruct (mixed_pipeline_declarations_sound_profile mparams TcAdmissible SgAdmissible TmfAdmissible params Admissible wnative native
    _ _ _ WConforming WResponds Premises Declarations) as [Sound Progress].
  destruct (source_pipeline_bound_check_sound _ _ _ _ _ Exact) as [arguments [Arguments [Callers [_ Candidate]]]].
  assert (StageCallers:source_pipeline_callers target (mixed_components target stages) arguments entries)
    by (unfold stages;rewrite mixed_pipeline_stage_profile_components;exact Callers).
  exists arguments;split;[exact Arguments|split;[exact Callers|split;[|split;[|exact Candidate]]]].
  - intros Conditions;apply mixed_pipeline_complete;assumption.
  - intros memory Conditions Outcome;apply mixed_pipeline_chained;assumption.
Qed.
(** The h100@v0 instance: the H100 [mma.sync] envelope (spec/profiles/h100_v0/MmaTf32Numerics.v, eleven
    allowances per instruction) and the documented-derived H100 [wgmma] parameters. Its [mma.sync] premises are
    [h100_mma_tf32_numerical_conformance] and [h100_mma_tf32_native_responds], the premises of the single-stage
    h100@v0 TF32 refinements ([source_api_tf32_conv_refinement_at] and the others at
    [h100_mma_tf32_envelope_parameters]). *)
Theorem source_mixed_pipeline_bound_check_sound_h100 : forall target components values entries evidence wnative native,
  h100_wgmma_tf32_documented_conformance wnative -> h100_wgmma_tf32_native_responds wnative ->
  (existsb (mixed_pipeline_mma_stageb target) components=true ->
    h100_mma_tf32_numerical_conformance native /\ h100_mma_tf32_native_responds native) ->
  source_mixed_pipeline_bound_check target components values entries evidence=true ->
  let stages:=map (mixed_pipeline_stage_profile h100_mma_tf32_envelope_parameters wgmma_tf32_documented_parameters
    wnative native target) components in
  exists arguments,source_pipeline_arguments target (map mixed_pipeline_component components) values=Some arguments /\
    source_pipeline_callers target (map mixed_pipeline_component components) arguments entries /\
    (mixed_pipeline_conditions target stages arguments entries ->
      exists memory,mixed_pipeline_outcome target stages arguments entries memory) /\
    (forall memory,mixed_pipeline_conditions target stages arguments entries ->
      mixed_pipeline_outcome target stages arguments entries memory ->
      mixed_pipeline_chain target stages arguments entries memory) /\
    (forall memory,source_pipeline_outcome target true (map mixed_pipeline_component components) arguments entries memory ->
      source_pipeline_outcome target false (map mixed_pipeline_component components) arguments entries memory).
Proof.
  exact (source_mixed_pipeline_bound_check_sound_profile _ h100_tc_profile_admissible h100_sg_profile_admissible
    h100_tmf_profile_admissible
    _ wgmma_documented_split_admissible).
Qed.
