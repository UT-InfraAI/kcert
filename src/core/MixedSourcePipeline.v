(** The extracted checker of mixed-policy source pipelines (#417).

    Each stage declares a numerical policy:
    - [PipelineExactPolicy]: an exact stage, related by byte equality. Stages
      with declared hardware or software arithmetic profiles are exact stages
      of the profile semantics of the target configuration.
    - [PipelineTf32Policy producers]: a stage of a session bound to
      [a100-tf32-mma/v1] whose native emission selects the TF32 tensor-core
      kernel. [producers] names, for every binding position, the producer of
      that caller view. The recipe's input and weight views must be declared:
      either an untouched caller argument or the output of the last earlier
      exact stage that binds the same pipeline argument
      ([pipeline_producer_checkb]).
      The same declaration admits a split-TF32 GEMM stage (#433) of the same
      policy whose emission selects the split-TF32 kernel; its A and B views
      must be declared likewise ([sg_producers_checkb]), and so does a
      2D/3D TF32 convolution stage (#443) whose emission selects the
      generalized convolution kernel (emit/Tf32ConvPrinter.v): its input and
      weight views, for a bias-free convolution ([tg_producers_checkb]). The convolution branch is tried
      after the Conv1d and split-TF32 branches, so every stage those admit
      takes the same branch. A strided transposed convolution stage (#496)
      whose emission selects the phase kernel (emit/Tf32PhaseConvPrinter.v,
      [tq_pipeline_plan]) declares its input and weight views likewise
      ([tq_producers_checkb]). A phase convolution with a general scalar epilogue
      (contraction.tf32_phase_epilogue, emit/Tf32PhaseEpiloguePrinter.v, [tqe_pipeline_plan])
      also declares every view its epilogue loads ([tqe_producers_checkb]).
      On a target with the [wgmma] and TMA capabilities (h100@v0), a stage that no earlier branch admits and whose
      emission selects the pre-split TF32 [wgmma] GEMM kernel (emit/WgmmaPresplitGemmPrinter.v, #798,
      [wp_pipeline_plan]) declares its two workspace views W_A and W_B likewise ([wp_producers_checkb]); its
      branch is tried last. Its relation is its own declared chain over those views
      (numerics/output/Tf32PipelineStage.v, [wp_mixed_stage]) under the [wgmma] device premise. On every other
      target, every A100 target among them, [wp_pipeline_plan] is [None] and the checker is the earlier one.
      On the same targets, a stage that no earlier branch (the pre-split one included) admits and whose emission
      selects the direct TF32 [wgmma] convolution kernel (emit/WgmmaConvPrinter.v, [wc_pipeline_plan]) declares
      its input and weight views as the convolution stage does ([tg_producers_checkb]); its branch is tried after
      the pre-split one. Its relation is the convolution's declared chain [tg_source_chain] within the budget of
      the [wgmma] envelope (numerics/output/Tf32PipelineStage.v, [wc_mixed_stage]). Without the [wgmma] and TMA
      capabilities [wc_pipeline_plan] is [None].
      On the same targets, a split-TF32 GEMM stage that no earlier branch admits and whose emission selects the
      in-kernel pre-split TF32 [wgmma] kernel (emit/WgmmaPresplitGemmPrinter.v [wpi_native_plan_of]: the
      pre-split kernel without the pre-pass, over the caller's A and B) declares its A and B views as the
      split-TF32 stage does ([sg_producers_checkb]); its branch is tried after the [wgmma] convolution. Its relation is the pre-split
      relation over the A and B words it read: the split chain [gt_chain] within [wsg_output_budget]
      (numerics/output/Tf32PipelineStage.v, [wpi_mixed_stage]). Without the [wgmma] and TMA capabilities
      [wpi_pipeline_plan] is [None].
      An im2col [wgmma] convolution with a general scalar epilogue fused into its accumulator store
      (emit/WgmmaConvEpiloguePrinter.v, [wce_pipeline_plan]; a stage requested as [contraction.tf32_wgmma
      [grid] ["conv"]] whose source has an epilogue recipe) follows the in-kernel pre-split branch of [PipelineTf32Policy].
      The stage declares its input and weight views and every view its epilogue loads
      ([tre_producers_checkb]). Its relation is the epilogue of the logged words of the [wgmma] machine, each
      within the [wgmma] convolution budget ([Tf32PipelineStage.wce_mixed_stage]). Without the [wgmma] and TMA
      capabilities [wce_pipeline_plan] is [None].
      Finally [wcm_pipeline_plan] admits a guard-free im2col convolution with a channel minimum.
      It checks the input, weight and bias producers. Each published pixel folds its channels in
      source order, under the same numerical premise as the guard-free convolution.
      A pre-split TF32 [wgmma] GEMM with a general scalar epilogue fused into its accumulator store
      (emit/WgmmaPresplitEpiloguePrinter.v, [wpe_pipeline_plan]; a stage requested as [contraction.tf32_wgmma [grid]
      ["presplit"]] whose source has a pre-split epilogue recipe, #1013) is the last branch of [PipelineTf32Policy],
      after the [wgmma] channel-fold one; it declares its two workspace views and every view its epilogue loads
      ([wpe_producers_checkb]). Its relation is the epilogue of the logged words of the pre-split machine, each within
      the pre-split budget ([Tf32PipelineStage.wpe_mixed_stage]). Without the [wgmma] and TMA capabilities
      [wpe_pipeline_plan] is [None].

    - [PipelineTf32PremisedPolicy producers premises] (#470): a stage of the same policy whose caller
      contract carries the value premises [premises], and whose native emission selects the guard-free row-run
      kernel ([tr_pipeline_plan]) or a guard-free direct window ([tn_pipeline_plan]). Its input and weight views are
      declared as for the convolution stage ([tg_producers_checkb]). Its relation holds when the premises hold
      on the memory the stage reads (numerics/output/Tf32PipelineStage.v, [tr_mixed_stage] and [tn_mixed_stage]).
      A row-run convolution with a general scalar epilogue (contraction.tf32_row_conv_epilogue,
      emit/Tf32RowConvEpiloguePrinter.v, [tre_pipeline_plan]) is tried after both; it also declares every view its
      epilogue loads ([tre_producers_checkb]). Its relation is the epilogue of words within the convolution budget,
      when the premises hold ([tre_mixed_stage]). No stage the earlier branches admit has an epilogue recipe.
      A row-run convolution with a general scalar epilogue whose store goes to its phase-interleaved index
      (contraction.tf32_row_conv_interleave, emit/Tf32RowConvInterleavePrinter.v, [tri_pipeline_plan]) is tried
      last; it declares its views as the epilogue stage does. Its relation is the epilogue stage's, written at the
      injective interleaved indices ([tri_mixed_stage]). An interleave recipe is never an epilogue recipe: the
      epilogue recipe's last tail instruction is [obase + p].
      A single-pass TF32 GEMM (contraction.tf32_mma_gemm, emit/Tf32MmaGemmPremisedPrinter.v, [tmf_pipeline_plan]) whose
      contract carries value premises covering A and B with a power of at most 54 is tried after all of those. It
      declares its A and B views as the split-TF32 stage does ([sg_producers_checkb]) and publishes its C view.
      Its relation is the declared single-pass chain [gt_chain] within the proved budget [tm_output_budget]
      of the guard-free machine (spec/machine/Tf32MmaGemmUnguarded.v), when the value and no-subnormal premises
      hold on the memory it reads (numerics/output/Tf32PipelineStage.v, [tmf_mixed_stage]); the budget is that of
      [Tf32MmaGemmPremisedRefinement.source_api_tf32_mma_gemm_premised_refinement_views_at]. No premise beyond
      those of that theorem is introduced.
      The same plan with a scalar epilogue (contraction.tf32_mma_gemm_epilogue, [tmef_pipeline_plan]) is tried after it. It
      also declares every view its epilogue loads ([tmef_producers_checkb]). Its relation is the epilogue of the logged
      words of the guard-free machine, each within the budget [tm_output_budget] of the chain [gt_chain]
      ([tmef_mixed_stage]; the budget is that of
      [Tf32MmaGemmEpiloguePremisedRefinement.source_api_tf32_mma_gemm_epilogue_premised_refinement_views_at]).

    - [PipelineTf32PartialsPolicy producers premises grid] (#1343): a stage of the same policy whose emission is
      the guard-free single-pass TF32 GEMM epilogue with GroupNorm moment partials
      ([contraction.tf32_mma_gemm_epilogue [grid, W]], emit/Tf32MmaGemmPartialsPlan.v, [tmp_pipeline_plan]). Its
      serial two-nest source declares one thread, so the policy carries the native launch [grid] (the public API takes
      it from the stage's own request, so it is the emitted kernel's grid); the width is the one the source declares
      ([tmp_source_width]). It declares its A and B views and every view its epilogue loads ([tmp_producers_checkb]),
      requires its partials view P bound to a caller argument that none of C, A, B and the epilogue views is bound to
      ([tmp_partials_apartb]), and publishes both outputs, C then P ([budget_output_bindings2]). Its relation is that of
      the epilogue stage at C, and at P the partials words ([tgp_partials_word]) over the C words the stage wrote
      (numerics/output/Tf32PipelineStage.v, [tmp_mixed_stage]; the budget is that of
      [Tf32MmaGemmPartialsRefinement.source_api_tf32_mma_gemm_partials_refinement_views_at]).

    - [PipelineTf32FlaggedPolicy producers flags] (design G2): a stage of the same policy that requested the
      pre-rounded, flag-gated convolution kernel ([kcert.window_prerounded], [tp_pipeline_plan],
      spec/machine/Tf32ConvFlagged.v). [flags] are exactly the two flagged premises of its kernel, in this
      order: the input view with its flag at its last element, and the weight view with its flag at its last
      element ([tp_flags_checkb]); its input and weight views are declared as for the convolution stage. Its
      relation is [tg_stage_relation] when the flagged premises hold on the memory the stage reads
      (numerics/output/Tf32PipelineStage.v, [tp_mixed_stage]). The premises are not checked here: an earlier
      exact stage that writes the views establishes them, and that link is at the trust boundary.
      A stage that requested the pre-rounded kernel has no plan of the guarded machine ([tg_native_plan_of]
      is [None] for it), so no other branch admits it.

    The bound check is the existing exact pipeline check over every component
    (every scheduled stage, the TF32 one included, is an exact source stage)
    together with the declarations. The TF32 premises it computes are exactly
    the static premises of [source_api_tf32_mma_refinement]. The soundness
    theorem is numerics/output/Tf32PipelineStage.v. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding NormalizedDeclarations NormalizedStructured.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext.
From Kcert.Framework Require Import SourceSubgroupAdmission.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Analyses Require Import base.InitializationEvidence base.NativeArgumentSeparation integer.SubgroupNativeOrigin.
From Kcert.Analyses.tf32mma Require Import Tf32MmaRecipe.
From Kcert.Analyses.ordered_gemm Require Import GemmRecipe.
From Kcert.Analyses.split_tf32 Require Import SplitTf32Recipe Tf32MmaGemmRecipe.
From Kcert.Analyses.plans Require Import Tf32MmaPlan.
From Kcert.Analyses.ordered_gemm Require Import GemmEpilogueTemplate.
From Kcert.Analyses.split_tf32 Require Import Tf32MmaGemmEpilogueRecipe.
From Kcert.Analyses.split_tf32 Require Import Tf32MmaGemmPartialsRecipe.
From Kcert.Analyses.plans Require Import Tf32MmaGemmPartialsPlan.
From Kcert.Spec.machine Require Import Tf32ConvContraction.
From Kcert.Analyses.tf32conv Require Import Tf32ConvRecipe Tf32ConvDischarge.
From Kcert.Emit Require Import Tf32ConvPlan ContractBoundsPrinter SubgroupNativeAdmission.
From Kcert.Framework Require Import SourceInputContract SourcePass SourceApi SourcePipeline SourceMixedPipeline.
From Kcert.Core Require Import Tf32NativeEmission SplitTf32SourcePlan.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Analyses.plans Require Import Tf32RowConvPlan.
From Kcert.Emit Require Import Tf32ConvPlan.
From Kcert.Spec.machine Require Import Tf32PhaseConvContraction.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseRecipe.
From Kcert.Analyses.plans Require Import Tf32PhaseConvPlan.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseEpilogueTemplate.
From Kcert.Analyses.plans Require Import Tf32PhaseConvPlan.
From Kcert.Analyses.tf32conv Require Import Tf32ConvEpilogueTemplate.
From Kcert.Analyses.plans Require Import Tf32RowConvPlan.
From Kcert.Analyses.tf32conv Require Import Tf32ConvInterleaveTemplate.
From Kcert.Analyses.plans Require Import Tf32RowConvPlan.
From Kcert.Emit Require Import WgmmaConvEpiloguePrinter.
From Kcert.Analyses.ordered_gemm Require Import GemmPresplitEpilogueTemplate.
From Kcert.Emit Require Import WgmmaPresplitEpiloguePrinter.
From Kcert.Spec.target Require Import Capabilities.
From Kcert.Analyses.ordered_gemm Require Import GemmPresplitRecipe.
From Kcert.Emit Require Import WgmmaPresplitGemmPrinter WgmmaWideGemmPrinter.
From Kcert.Spec.machine Require Import WgmmaConvContraction.
From Kcert.Emit Require Import WgmmaConvPrinter.
From Kcert.Analyses.tf32conv Require Import WgmmaConvFoldRecipe WgmmaPhaseStoreRecipe WgmmaConvMomentsRecipe.
From Kcert.Emit Require Import WgmmaConvFoldPlan WgmmaPhaseStorePrinter WgmmaConvMomentsPlan WgmmaVolumePhaseSlicePrinter.
From Kcert.Analyses.tf32conv Require Import WgmmaVolumePhaseSlice.
Import ListNotations.

Inductive source_pipeline_policy :=
 | PipelineExactPolicy
 | PipelineTf32Policy (producers:list source_pipeline_producer)
 | PipelineTf32PremisedPolicy (producers:list source_pipeline_producer) (premises:list value_premise)
 | PipelineTf32FlaggedPolicy (producers:list source_pipeline_producer) (flags:list flag_premise)
 | PipelineTf32PartialsPolicy (producers:list source_pipeline_producer) (premises:list value_premise) (grid:Z).
Record source_mixed_pipeline_component target := {
  mixed_pipeline_component:source_pipeline_component target;
  mixed_pipeline_policy:source_pipeline_policy
}.
Arguments mixed_pipeline_component {target}.
Arguments mixed_pipeline_policy {target}.
Definition make_source_mixed_pipeline_component target (component:source_pipeline_component target) policy :=
  {|mixed_pipeline_component:=component;mixed_pipeline_policy:=policy|}.

Definition normalized_single_function (source:normalized_module) : option normalized_function :=
  match module_items source with
  | [GpuModuleItem gpu]=>match gpu_module_functions gpu with [function]=>Some function | _=>None end
  | _=>None end.
Definition tc_pipeline_bits target : Z :=
  match config_address_width (source_contract_memory target) GlobalDomain with Index32=>32 | Index64=>64 end.
(** The TF32 plan of a component: the premises of [source_api_tf32_mma_refinement]
    for the scheduled stage's single function. *)
Definition tc_pipeline_plan target (component:source_pipeline_component target) : option (tc_print_plan*tc_recipe) :=
  let session:=pipeline_session _ component in
  let original:=source_api_native_origin target session in
  let source:=stage_source _ _ _ _ _ (pipeline_handle _ component) in
  match contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source,
    normalized_single_function source with
  | Some sites,Some function=>
    match tc_native_plan_of (Some original) (tc_pipeline_bits target)
      (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function,
      tc_check_recipe function with
    | Some plan,Some recipe=>Some (plan,recipe)
    | _,_=>None end
  | _,_=>None end.

(** The split-TF32 GEMM plan of a component: the premises of
    [source_api_split_tf32_refinement_views]. *)
Definition sg_pipeline_plan target (component:source_pipeline_component target) : option (sg_print_plan*gm_recipe) :=
  let session:=pipeline_session _ component in
  let original:=source_api_native_origin target session in
  let source:=stage_source _ _ _ _ _ (pipeline_handle _ component) in
  match contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source,
    normalized_single_function source with
  | Some sites,Some function=>
    match sg_native_plan_of (Some original) (tc_pipeline_bits target)
      (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function,
      sg_check_recipe function with
    | Some plan,Some recipe=>Some (plan,recipe)
    | _,_=>None end
  | _,_=>None end.
(** The 2D/3D TF32 convolution plan of a component (#443): the premises of
    [source_api_tf32_conv_refinement]. *)
Definition tg_pipeline_plan target (component:source_pipeline_component target) : option (tg_print_plan*tg_recipe) :=
  let session:=pipeline_session _ component in
  let original:=source_api_native_origin target session in
  let source:=stage_source _ _ _ _ _ (pipeline_handle _ component) in
  match contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source,
    normalized_single_function source with
  | Some sites,Some function=>
    match tg_native_plan_of (Some original) (tc_pipeline_bits target)
      (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function,
      tg_check_recipe function with
    | Some plan,Some recipe=>Some (plan,recipe)
    | _,_=>None end
  | _,_=>None end.
(** The pre-rounded, flag-gated convolution plan of a component (design G2). *)
Definition tp_pipeline_plan target (component:source_pipeline_component target) : option (tg_print_plan*tg_recipe) :=
  let session:=pipeline_session _ component in
  let original:=source_api_native_origin target session in
  let source:=stage_source _ _ _ _ _ (pipeline_handle _ component) in
  match contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source,
    normalized_single_function source with
  | Some sites,Some function=>
    match tp_native_plan_of (Some original) (tc_pipeline_bits target)
      (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function,
      tg_check_recipe function with
    | Some plan,Some recipe=>Some (plan,recipe)
    | _,_=>None end
  | _,_=>None end.
(** The declared flagged premises are exactly the two the kernel reads: the input view with its flag at
    [tp_flag_x], then the weight view with its flag at [tp_flag_w]. *)
Definition tp_flags_checkb (flags:list flag_premise) (plan:tg_print_plan) (recipe:tg_recipe) :=
  match flags with
  | [fx;fw]=>Nat.eqb (flag_argument fx) (tgr_input_position recipe) && Z.eqb (flag_index fx) (Z.of_nat (tp_flag_x plan)) &&
    Nat.eqb (flag_argument fw) (tgr_weight_position recipe) && Z.eqb (flag_index fw) (Z.of_nat (tp_flag_w plan))
  | _=>false end.
(** The row-run convolution plan of a component under value premises (#470): the premises of
    [Tf32RowConvRefinement.source_api_tf32_row_conv_refinement]. *)
Definition tr_pipeline_plan target (component:source_pipeline_component target) premises : option (tg_print_plan*tg_recipe) :=
  let session:=pipeline_session _ component in
  let original:=source_api_native_origin target session in
  let source:=stage_source _ _ _ _ _ (pipeline_handle _ component) in
  match contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source,
    normalized_single_function source with
  | Some sites,Some function=>
    match tr_native_plan_of premises (Some original) (tc_pipeline_bits target)
      (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function,
      tg_check_recipe function with
    | Some plan,Some recipe=>Some (plan,recipe)
    | _,_=>None end
  | _,_=>None end.
(** Whether a row-run stage requested packed tiles (#534, [contraction.tf32_row_packed]): its kernel is then the
    packed machine of [Tf32RowConvRefinement.source_api_tf32_row_conv_packed_refinement]. *)
Definition tr_pipeline_packed target (component:source_pipeline_component target) : bool :=
  match normalized_single_function (stage_source _ _ _ _ _ (pipeline_handle _ component)) with
  | Some function=>tr_packed_requestedb function
  | None=>false end.
(** A premised direct window, either an explicitly narrow window or an
    unpadded, unit-stride, unit-dilation window with direct weights. Require the
    guard-free printer's selection. Retain the base plan for the shared
    geometry and output relation. *)
Definition tn_pipeline_plan target (component:source_pipeline_component target) premises : option (tg_print_plan*tg_recipe) :=
  let session:=pipeline_session _ component in
  let original:=source_api_native_origin target session in
  let source:=stage_source _ _ _ _ _ (pipeline_handle _ component) in
  match contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source,
    normalized_single_function source with
  | Some sites,Some function=>
    let flags:=native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session) in
    let bits:=tc_pipeline_bits target in
    match tq_native_plan_of (Some original) bits flags sites function,
      sg_native_plan_of (Some original) bits flags sites function,
      tc_native_plan_of (Some original) bits flags sites function,
      tg_native_plan_of (Some original) bits flags sites function,
      tg_premised_plan_of premises (Some original) bits flags sites function,tg_check_recipe function with
    | None,None,None,Some plan,Some _,Some recipe=>
      let shape:=tgp_shape plan in
      if tg_free_window_requestedb (Some original) bits flags sites function ||
         (negb (tg_affineb shape) && negb (tg_weight_flipped shape))
      then Some (plan,recipe) else None
    | _,_,_,_,_,_=>None end
  | _,_=>None end.
(** The row-run convolution with a general scalar epilogue under value premises (contraction.tf32_row_conv_epilogue):
    the premises of [Tf32RowConvEpilogueRefinement.source_api_tf32_row_conv_epilogue_refinement_views]. *)
Definition tre_pipeline_plan target (component:source_pipeline_component target) premises : option (tre_print_plan*tge_recipe) :=
  let session:=pipeline_session _ component in
  let original:=source_api_native_origin target session in
  let source:=stage_source _ _ _ _ _ (pipeline_handle _ component) in
  match contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source,
    contract_native_alignment_plan (subgroup_origin_parameters original) (session_schema _ session) source,
    normalized_single_function source with
  | Some sites,Some aligned,Some function=>
    match tre_native_plan_of premises (Some original) (tc_pipeline_bits target)
      (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites aligned function,
      tge_check_recipe function with
    | Some plan,Some recipe=>Some (plan,recipe)
    | _,_=>None end
  | _,_,_=>None end.
(** The row-run convolution with a general scalar epilogue and a phase-interleaved store under value premises
    (contraction.tf32_row_conv_interleave): the premises of
    [Tf32RowConvInterleaveRefinement.source_api_tf32_row_conv_interleave_refinement_views]. *)
Definition tri_pipeline_plan target (component:source_pipeline_component target) premises : option (tri_print_plan*tgi_recipe) :=
  let session:=pipeline_session _ component in
  let original:=source_api_native_origin target session in
  let source:=stage_source _ _ _ _ _ (pipeline_handle _ component) in
  match contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source,
    normalized_single_function source with
  | Some sites,Some function=>
    match tri_native_plan_of premises (Some original) (tc_pipeline_bits target)
      (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites 1%Z function,
      tgi_check_recipe function with
    | Some plan,Some recipe=>Some (plan,recipe)
    | _,_=>None end
  | _,_=>None end.
(** The guard-free single-pass TF32 GEMM plan of a component under value premises ([contraction.tf32_mma_gemm],
    emit/Tf32MmaGemmPremisedPrinter.v): the premises of
    [Tf32MmaGemmPremisedRefinement.source_api_tf32_mma_gemm_premised_refinement_views_at]. The plan exists only when
    the premises cover A and B with a power of at most 54 ([tm_premises_dischargeb]) and the chain is at most
    [tm_free_kact_limit] long and the source has no mask (a triangular mask, admitted by the pass since #1334, is
    not a pipeline stage); the native machine is the default schedule's. *)
Definition tmf_pipeline_plan target (component:source_pipeline_component target) premises : option (tm_print_plan*gm_recipe) :=
  let session:=pipeline_session _ component in
  let original:=source_api_native_origin target session in
  let source:=stage_source _ _ _ _ _ (pipeline_handle _ component) in
  match contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source,
    normalized_single_function source with
  | Some sites,Some function=>
    match tmf_native_plan_of premises (Some original) (tc_pipeline_bits target)
      (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function,
      tm_check_recipe function with
    | Some plan,Some recipe=>if tm_recipe_unmaskedb recipe then Some (plan,recipe) else None
    | _,_=>None end
  | _,_=>None end.
(** The guard-free single-pass TF32 GEMM with a scalar epilogue under value premises
    ([contraction.tf32_mma_gemm_epilogue], emit/Tf32MmaGemmPremisedPrinter.v, [tmef_native_plan_of]): the premises of
    [Tf32MmaGemmEpiloguePremisedRefinement.source_api_tf32_mma_gemm_epilogue_premised_refinement_views_at]. As the plain
    plan it exists only when the premises cover A and B with a power of at most 54 and the chain is at most
    [tm_free_kact_limit] long; the native machine is the default schedule's. *)
Definition tmef_pipeline_plan target (component:source_pipeline_component target) premises : option (tme_print_plan*ge_recipe) :=
  let session:=pipeline_session _ component in
  let original:=source_api_native_origin target session in
  let source:=stage_source _ _ _ _ _ (pipeline_handle _ component) in
  match contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source,
    normalized_single_function source with
  | Some sites,Some function=>
    match tmef_native_plan_of premises (Some original) (tc_pipeline_bits target)
      (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function,
      te_check_recipe function with
    | Some plan,Some recipe=>Some (plan,recipe)
    | _,_=>None end
  | _,_=>None end.
(** The guard-free single-pass TF32 GEMM epilogue with GroupNorm moment partials under value premises (#1343,
    [contraction.tf32_mma_gemm_epilogue [grid, W]], emit/Tf32MmaGemmPartialsPlan.v): the premises of
    [Tf32MmaGemmPartialsRefinement.source_api_tf32_mma_gemm_partials_refinement_views_at]. The serial two-nest source
    declares one thread, so the launch [grid] is the policy's ([PipelineTf32PartialsPolicy]); the width [W] is the
    one the source declares ([tmp_source_width]). *)
Definition tmp_pipeline_width (function:normalized_function) : option nat :=
  match decode_normalized_function Index64 function with
  | Some decoded=>tmp_source_width (decoded_function_parameters decoded) (decoded_body (decoded_function_region decoded))
  | None=>None end.
Definition tmp_pipeline_plan target (component:source_pipeline_component target) premises (grid:Z)
    : option (tmp_print_plan*tmp_recipe) :=
  let session:=pipeline_session _ component in
  let original:=source_api_native_origin target session in
  let source:=stage_source _ _ _ _ _ (pipeline_handle _ component) in
  match contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source,
    normalized_single_function source with
  | Some sites,Some function=>
    match tmp_pipeline_width function with
    | Some W=>
      match tmp_native_plan_of premises (Some original) (tc_pipeline_bits target)
        (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites grid W function,
        tmp_check_recipe W function with
      | Some plan,Some recipe=>Some (plan,recipe)
      | _,_=>None end
    | None=>None end
  | _,_=>None end.
(** The strided transposed (phase) convolution plan of a component (#496): the premises of
    [Tf32PhaseConvNativeRefinement.source_api_tf32_phase_conv_refinement]. *)
Definition tq_pipeline_plan target (component:source_pipeline_component target) : option (tq_print_plan*tq_recipe) :=
  let session:=pipeline_session _ component in
  let original:=source_api_native_origin target session in
  let source:=stage_source _ _ _ _ _ (pipeline_handle _ component) in
  match contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source,
    normalized_single_function source with
  | Some sites,Some function=>
    match tq_native_plan_of (Some original) (tc_pipeline_bits target)
      (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function,
      tq_check_recipe function with
    | Some plan,Some recipe=>Some (plan,recipe)
    | _,_=>None end
  | _,_=>None end.
(** The phase convolution with a general scalar epilogue (contraction.tf32_phase_epilogue): the premises of
    [Tf32PhaseEpilogueNativeRefinement.source_api_tf32_phase_epilogue_refinement_views]. *)
Definition tqe_pipeline_plan target (component:source_pipeline_component target) : option (tqe_print_plan*tqe_recipe) :=
  let session:=pipeline_session _ component in
  let original:=source_api_native_origin target session in
  let source:=stage_source _ _ _ _ _ (pipeline_handle _ component) in
  match contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source,
    normalized_single_function source with
  | Some sites,Some function=>
    match tqe_native_plan_of (Some original) (tc_pipeline_bits target)
      (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function,
      tqe_check_recipe function with
    | Some plan,Some recipe=>Some (plan,recipe)
    | _,_=>None end
  | _,_=>None end.
(** The pre-split TF32 [wgmma] GEMM plan of a component (#798): the premises of
    [Tf32PipelineStage.source_api_presplit_tf32_wgmma_refinement_views_at]. It exists only on a target whose
    native emission tries the pre-split kernel (the [wgmma] and TMA capabilities, core/Tf32NativeEmission.v). *)
Definition wp_pipeline_targetb target :=
  target_capableb capability_wgmma target && source_tf32_wgmma_tma_targetb target.
Definition wp_pipeline_plan target (component:source_pipeline_component target) : option (wp_print_plan*gps_recipe) :=
  if wp_pipeline_targetb target then
  let session:=pipeline_session _ component in
  let original:=source_api_native_origin target session in
  let source:=stage_source _ _ _ _ _ (pipeline_handle _ component) in
  match contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source,
    normalized_single_function source with
  | Some sites,Some function=>
    match wp_native_plan_of (Some original) (tc_pipeline_bits target)
      (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function,
      gps_check_recipe function with
    | Some plan,Some recipe=>Some (plan,recipe)
    | _,_=>None end
  | _,_=>None end
  else None.
Theorem wp_pipeline_plan_without_wgmma : forall target component,
  wp_pipeline_targetb target=false -> wp_pipeline_plan target component=None.
Proof. intros target component Incapable;unfold wp_pipeline_plan;rewrite Incapable;reflexivity. Qed.
(** The direct TF32 [wgmma] convolution plan of a component: the premises of
    [Tf32PipelineStage.source_api_tf32_wgmma_conv_refinement_views_at]. It exists only on a target with the [wgmma]
    and TMA capabilities, as the pre-split plan. *)
Definition wc_pipeline_plan target (component:source_pipeline_component target) : option (wc_print_plan*tg_recipe) :=
  if wp_pipeline_targetb target then
  let session:=pipeline_session _ component in
  let original:=source_api_native_origin target session in
  let source:=stage_source _ _ _ _ _ (pipeline_handle _ component) in
  match contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source,
    normalized_single_function source with
  | Some sites,Some function=>
    match wc_native_plan_of (Some original) (tc_pipeline_bits target)
      (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function,
      tg_check_recipe function with
    | Some plan,Some recipe=>Some (plan,recipe)
    | _,_=>None end
  | _,_=>None end
  else None.
Theorem wc_pipeline_plan_without_wgmma : forall target component,
  wp_pipeline_targetb target=false -> wc_pipeline_plan target component=None.
Proof. intros target component Incapable;unfold wc_pipeline_plan;rewrite Incapable;reflexivity. Qed.
(** The in-kernel pre-split TF32 [wgmma] GEMM plan of a component: the premises of
    [Tf32PipelineStage.source_api_presplit_inkernel_refinement_views_at]. It exists only on a target with the
    [wgmma] and TMA capabilities, as the pre-split plan. *)
Definition wpi_pipeline_plan target (component:source_pipeline_component target) : option (wpi_print_plan*gm_recipe) :=
  if wp_pipeline_targetb target then
  let session:=pipeline_session _ component in
  let original:=source_api_native_origin target session in
  let source:=stage_source _ _ _ _ _ (pipeline_handle _ component) in
  match contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source,
    normalized_single_function source with
  | Some sites,Some function=>
    match wpi_native_plan_of (Some original) (tc_pipeline_bits target)
      (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function,
      gm_check_recipe function with
    | Some plan,Some recipe=>Some (plan,recipe)
    | _,_=>None end
  | _,_=>None end
  else None.
Theorem wpi_pipeline_plan_without_wgmma : forall target component,
  wp_pipeline_targetb target=false -> wpi_pipeline_plan target component=None.
Proof. intros target component Incapable;unfold wpi_pipeline_plan;rewrite Incapable;reflexivity. Qed.
(** A fused channel minimum reads input, weight and bias. Its scalar argument
    counts images and each image owns one output word per spatial position. *)
Definition wcm_pipeline_plan target (component:source_pipeline_component target) : option (wcm_print_plan*wcm_recipe) :=
  if wp_pipeline_targetb target then
    let session:=pipeline_session _ component in let original:=source_api_native_origin target session in
    let source:=stage_source _ _ _ _ _ (pipeline_handle _ component) in
    match contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source,
      normalized_single_function source with
    | Some sites,Some f=>wcm_native_plan_of (Some original) (tc_pipeline_bits target)
      (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites f
    | _,_=>None end
  else None.

Definition wci_pipeline_plan target (component:source_pipeline_component target) : option (wci_print_plan*wci_recipe) :=
  if wp_pipeline_targetb target then
    let session:=pipeline_session _ component in let original:=source_api_native_origin target session in
    let source:=stage_source _ _ _ _ _ (pipeline_handle _ component) in
    match contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source,
      normalized_single_function source,pipeline_native_dimensions _ component with
    | Some sites,Some f,Some dims=>wci_native_plan_of (Some original) (tc_pipeline_bits target)
      (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites (wci_scheduled_function dims f)
    | _,_,_=>None end
  else None.

Definition vps_pipeline_plan target (component:source_pipeline_component target) : option (wce_print_plan*vps_recipe) :=
  if wp_pipeline_targetb target then
    let session:=pipeline_session _ component in let origin:=source_api_native_origin target session in
    let source:=stage_source _ _ _ _ _ (pipeline_handle _ component) in
    match pipeline_native_dimensions _ component with
    | Some dims=>match vps_module_plan (Some origin) (tc_pipeline_bits target) Index64
        (subgroup_origin_parameters origin) (session_schema _ session) dims source with
      | Some (_,_,plan,slice)=>Some (plan,slice) | None=>None end
    | None=>None end
  else None.

(** The im2col [wgmma] conv with half-tile fragment moments (#988, emit/WgmmaConvMomentsPlan.v): the retained
    serial reference of the request, planned at the stage's native dimensions as the phase store is
    ([WgmmaConvMomentsRefinement.source_api_tf32_wgmma_conv_moments_refinement_views_at]). *)
Definition wcmm_pipeline_plan target (component:source_pipeline_component target) : option (wcmm_print_plan*wcmm_recipe) :=
  if wp_pipeline_targetb target then
    let session:=pipeline_session _ component in let original:=source_api_native_origin target session in
    let source:=stage_source _ _ _ _ _ (pipeline_handle _ component) in
    match contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source,
      normalized_single_function source,pipeline_native_dimensions _ component with
    | Some sites,Some f,Some dims=>wcmm_native_plan_of (Some original) (tc_pipeline_bits target)
      (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites (wci_scheduled_function dims f)
    | _,_,_=>None end
  else None.
(** The fused stage reads the input, the weight and the anchor views. *)
Definition wcmm_producers_checkb earlier bindings producers (r:wcmm_recipe) :=
  Nat.eqb (List.length producers) (List.length bindings) &&
  forallb (fun pos=>match nth_error bindings pos,nth_error producers pos with
    | Some binding,Some producer=>pipeline_producer_checkb earlier binding producer
    | _,_=>false end) [wcmm_input_position r;wcmm_weight_position r;wcmm_anchor_position r].

(** The wide single-TF32 [wgmma] GEMM plan of a component ([contraction.tf32_wgmma [grid] ["wide"]], #598): the premises of
    [WgmmaWideViewsRefinement.source_api_tf32_wgmma_wide_refinement_views_at]. The split body ([["wide-split"]]) has no plan
    here. It exists only on a target whose native emission tries the wgmma kernels. Its producers are those of the
    split-TF32 GEMM stage: the A and B views ([sg_producers_checkb]). *)
Definition ww_pipeline_plan target (component:source_pipeline_component target) : option (ww_print_plan*gm_recipe) :=
  if wp_pipeline_targetb target then
  let session:=pipeline_session _ component in
  let original:=source_api_native_origin target session in
  let source:=stage_source _ _ _ _ _ (pipeline_handle _ component) in
  match contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source,
    normalized_single_function source with
  | Some sites,Some function=>
    match ww_native_plan_of (Some original) (tc_pipeline_bits target)
      (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function,
      ww_recipe_of function with
    | Some plan,Some (split,recipe)=>if split || wwp_split plan then None else Some (plan,recipe)
    | _,_=>None end
  | _,_=>None end
  else None.
Theorem ww_pipeline_plan_without_wgmma : forall target component,
  wp_pipeline_targetb target=false -> ww_pipeline_plan target component=None.
Proof. intros target component Incapable;unfold ww_pipeline_plan;rewrite Incapable;reflexivity. Qed.

Definition wcm_producers_checkb earlier bindings producers (r:wcm_recipe) :=
  Nat.eqb (List.length producers) (List.length bindings) &&
  forallb (fun pos=>match nth_error bindings pos,nth_error producers pos with
    | Some binding,Some producer=>pipeline_producer_checkb earlier binding producer
    | _,_=>false end) [wcm_input_position r;wcm_weight_position r;wcm_bias_position r].

(** The im2col [wgmma] convolution with a general scalar epilogue fused into its accumulator store
    (emit/WgmmaConvEpiloguePrinter.v): the premises of
    [WgmmaConvEpilogueRefinement.source_api_tf32_wgmma_conv_epilogue_refinement_views_at]. It exists only on a target
    with the [wgmma] and TMA capabilities, as the plain [wgmma] convolution plan. *)
Definition wce_pipeline_plan target (component:source_pipeline_component target) : option (wce_print_plan*tge_recipe) :=
  if wp_pipeline_targetb target then
  let session:=pipeline_session _ component in
  let original:=source_api_native_origin target session in
  let source:=stage_source _ _ _ _ _ (pipeline_handle _ component) in
  match contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source,
    normalized_single_function source with
  | Some sites,Some function=>
    match wce_native_plan_of (Some original) (tc_pipeline_bits target)
      (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function,
      tge_check_recipe function with
    | Some plan,Some recipe=>Some (plan,recipe)
    | _,_=>None end
  | _,_=>None end
  else None.
Theorem wce_pipeline_plan_without_wgmma : forall target component,
  wp_pipeline_targetb target=false -> wce_pipeline_plan target component=None.
Proof. intros target component Incapable;unfold wce_pipeline_plan;rewrite Incapable;reflexivity. Qed.
(** The pre-split [wgmma] GEMM with a general scalar epilogue fused into its accumulator store
    (emit/WgmmaPresplitEpiloguePrinter.v, #1013): the premises of
    [WgmmaPresplitEpilogueRefinement.source_api_presplit_tf32_wgmma_epilogue_refinement_views_at]. It exists only on a
    target with the [wgmma] and TMA capabilities, as the plain pre-split plan. *)
Definition wpe_pipeline_plan target (component:source_pipeline_component target) : option (wpe_print_plan*gpe_recipe) :=
  if wp_pipeline_targetb target then
  let session:=pipeline_session _ component in
  let original:=source_api_native_origin target session in
  let source:=stage_source _ _ _ _ _ (pipeline_handle _ component) in
  match contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source,
    normalized_single_function source with
  | Some sites,Some function=>
    match wpe_native_plan_of (Some original) (tc_pipeline_bits target)
      (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function,
      gpe_check_recipe function with
    | Some plan,Some recipe=>Some (plan,recipe)
    | _,_=>None end
  | _,_=>None end
  else None.
Theorem wpe_pipeline_plan_without_wgmma : forall target component,
  wp_pipeline_targetb target=false -> wpe_pipeline_plan target component=None.
Proof. intros target component Incapable;unfold wpe_pipeline_plan;rewrite Incapable;reflexivity. Qed.
(** The pre-split stage declares the producers of its two workspace views. *)
Definition wp_producers_checkb earlier bindings producers (recipe:gps_recipe) :=
  Nat.eqb (List.length producers) (List.length bindings) &&
  forallb (fun position=>match nth_error bindings position,nth_error producers position with
    | Some binding,Some producer=>pipeline_producer_checkb earlier binding producer
    | _,_=>false end) [gpos_a (gpr_positions recipe);gpos_b (gpr_positions recipe)].
(** The pre-split epilogue stage declares the producers of its two workspace views and of every view its epilogue
    loads. *)
Definition wpe_producers_checkb earlier bindings producers (recipe:gpe_recipe) :=
  Nat.eqb (List.length producers) (List.length bindings) &&
  forallb (fun position=>match nth_error bindings position,nth_error producers position with
    | Some binding,Some producer=>pipeline_producer_checkb earlier binding producer
    | _,_=>false end)
    ([gpos_a (gpr_positions (gper_gemm recipe));gpos_b (gpr_positions (gper_gemm recipe))]++map snd (gper_views recipe)).
(** A bias-free convolution (the stage relation is then the [tc] form). *)
Definition tg_producers_checkb earlier bindings producers (recipe:tg_recipe) :=
  negb (tg_bias (tgr_shape recipe)) && Nat.eqb (List.length producers) (List.length bindings) &&
  forallb (fun position=>match nth_error bindings position,nth_error producers position with
    | Some binding,Some producer=>pipeline_producer_checkb earlier binding producer
    | _,_=>false end) [tgr_input_position recipe;tgr_weight_position recipe].
Definition vps_producers_checkb earlier bindings producers (recipe:vps_recipe) :=
  Nat.eqb (List.length producers) (List.length bindings) &&
  forallb (fun position=>match nth_error bindings position,nth_error producers position with
    | Some binding,Some producer=>pipeline_producer_checkb earlier binding producer
    | _,_=>false end) [vps_input recipe;vps_weight recipe].
Definition sg_producers_checkb earlier bindings producers (recipe:gm_recipe) :=
  Nat.eqb (List.length producers) (List.length bindings) &&
  forallb (fun position=>match nth_error bindings position,nth_error producers position with
    | Some binding,Some producer=>pipeline_producer_checkb earlier binding producer
    | _,_=>false end) [gpos_a (gmr_positions recipe);gpos_b (gmr_positions recipe)].

(** The GEMM epilogue stage declares the producers of its A and B views and of every view its epilogue loads. *)
Definition tmef_producers_checkb earlier bindings producers (recipe:ge_recipe) :=
  Nat.eqb (List.length producers) (List.length bindings) &&
  forallb (fun position=>match nth_error bindings position,nth_error producers position with
    | Some binding,Some producer=>pipeline_producer_checkb earlier binding producer
    | _,_=>false end)
    ([gpos_a (gmr_positions (ger_gemm recipe));gpos_b (gmr_positions (ger_gemm recipe))]++map snd (ger_views recipe)).

(** The partials stage declares the producers of its A and B views and of every view its epilogue loads. *)
Definition tmp_read_positions (recipe:tmp_recipe) :=
  [gpos_a (tmpr_positions recipe);gpos_b (tmpr_positions recipe)]++map snd (tmpr_views recipe).
Definition tmp_producers_checkb earlier bindings producers (recipe:tmp_recipe) :=
  Nat.eqb (List.length producers) (List.length bindings) &&
  forallb (fun position=>match nth_error bindings position,nth_error producers position with
    | Some binding,Some producer=>pipeline_producer_checkb earlier binding producer
    | _,_=>false end) (tmp_read_positions recipe).
(** The partials view P is bound to a caller argument that no other view of the stage (C, A, B, every epilogue view)
    is bound to: at the pipeline level P is disjoint from them, besides the contract's no-alias flag. *)
Definition tmp_partials_apartb (bindings:list source_pipeline_argument) (recipe:tmp_recipe) :=
  match nth_error bindings (tmpr_partials_position recipe) with
  | Some (PipelineArgument p)=>
    forallb (fun position=>match nth_error bindings position with
      | Some (PipelineArgument other)=>negb (Nat.eqb other p)
      | Some (PipelineIndex _)=>true
      | None=>false end) (gpos_c (tmpr_positions recipe)::tmp_read_positions recipe)
  | _=>false end.
(** A budget stage with two outputs publishes both: C, then P. *)
Definition budget_output_bindings2 (bindings:list source_pipeline_argument) first second :=
 match nth_error bindings first,nth_error bindings second with Some o,Some p=>[o;p] | _,_=>bindings end.

Definition tc_producers_checkb earlier bindings producers (recipe:tc_recipe) :=
  Nat.eqb (List.length producers) (List.length bindings) &&
  forallb (fun position=>match nth_error bindings position,nth_error producers position with
    | Some binding,Some producer=>pipeline_producer_checkb earlier binding producer
    | _,_=>false end) [tcr_input_position recipe;tcr_weight_position recipe].
(** The phase plan has no bias. *)
Definition tq_producers_checkb earlier bindings producers (recipe:tq_recipe) :=
  Nat.eqb (List.length producers) (List.length bindings) &&
  forallb (fun position=>match nth_error bindings position,nth_error producers position with
    | Some binding,Some producer=>pipeline_producer_checkb earlier binding producer
    | _,_=>false end) [tqr_input_position recipe;tqr_weight_position recipe].
(** The epilogue stage declares its input and weight views and every view its epilogue loads. *)
Definition tqe_producers_checkb earlier bindings producers (recipe:tqe_recipe) :=
  Nat.eqb (List.length producers) (List.length bindings) &&
  forallb (fun position=>match nth_error bindings position,nth_error producers position with
    | Some binding,Some producer=>pipeline_producer_checkb earlier binding producer
    | _,_=>false end) ([tqr_input_position (tqer_phase recipe);tqr_weight_position (tqer_phase recipe)]++map snd (tqer_views recipe)).
(** The row-run epilogue stage declares its input and weight views and every view its epilogue loads. *)
Definition tre_producers_checkb earlier bindings producers (recipe:tge_recipe) :=
  Nat.eqb (List.length producers) (List.length bindings) &&
  forallb (fun position=>match nth_error bindings position,nth_error producers position with
    | Some binding,Some producer=>pipeline_producer_checkb earlier binding producer
    | _,_=>false end)
    ([tgr_input_position (tger_conv recipe);tgr_weight_position (tger_conv recipe)]++map snd (tger_views recipe)).
(** A checked budget recipe publishes only its output view. Its read-only
    input and weight bindings do not supersede an earlier exact producer.
    Missing output bindings keep the conservative full history. Exact stages
    retain all their bindings, including the existing declaration behavior. *)
Definition budget_output_bindings (bindings:list source_pipeline_argument) position :=
 match nth_error bindings position with Some output=>[output] | None=>bindings end.
Theorem budget_output_bindings_found : forall bindings position output,
 nth_error bindings position=Some output -> budget_output_bindings bindings position=[output].
Proof. intros;unfold budget_output_bindings;rewrite H;reflexivity. Qed.
Theorem budget_output_caller_unchanged : forall earlier output argument,
 pipeline_binds argument [output]=false ->
 pipeline_producer_checkb (earlier++[(false,[output])]) (PipelineArgument argument) PipelineProducerCaller=
 pipeline_producer_checkb earlier (PipelineArgument argument) PipelineProducerCaller.
Proof.
 intros earlier output argument Readonly;unfold pipeline_producer_checkb.
 rewrite forallb_app.
 change (forallb (fun stage=>negb (pipeline_binds argument (snd stage))) earlier &&
   (negb (pipeline_binds argument [output]) && true)=
   forallb (fun stage=>negb (pipeline_binds argument (snd stage))) earlier).
 rewrite Readonly;cbn;apply Bool.andb_true_r.
Qed.
Theorem budget_output_caller_written_refused : forall earlier argument,
 pipeline_producer_checkb (earlier++[(false,[PipelineArgument argument])])
  (PipelineArgument argument) PipelineProducerCaller=false.
Proof.
 intros;unfold pipeline_producer_checkb;rewrite forallb_app;cbn [forallb snd pipeline_binds existsb].
 rewrite Nat.eqb_refl;cbn;apply Bool.andb_false_r.
Qed.
Theorem budget_output_not_exact_producer : forall earlier output argument,
 pipeline_producer_checkb (earlier++[(false,[output])]) (PipelineArgument argument)
  (PipelineProducerStage (List.length earlier))=false.
Proof.
 intros;unfold pipeline_producer_checkb.
 rewrite nth_error_app2 by lia;rewrite Nat.sub_diag;reflexivity.
Qed.
Theorem budget_output_exact_producer_preserved : forall earlier output argument stage,
 pipeline_binds argument [output]=false ->
 pipeline_producer_checkb earlier (PipelineArgument argument) (PipelineProducerStage stage)=true ->
 pipeline_producer_checkb (earlier++[(false,[output])]) (PipelineArgument argument) (PipelineProducerStage stage)=true.
Proof.
 intros earlier output argument stage Readonly Given.
 unfold pipeline_producer_checkb in Given|-*.
 destruct (nth_error earlier stage) as [[exact bindings]|] eqn:At;[|discriminate].
 assert (Bound:(stage<List.length earlier)%nat) by (apply nth_error_Some;rewrite At;discriminate).
 rewrite nth_error_app1 by exact Bound;rewrite At.
 rewrite skipn_app,forallb_app.
 replace (S stage-List.length earlier)%nat with 0%nat by lia.
 change (exact && pipeline_binds argument bindings &&
   (forallb (fun later=>negb (pipeline_binds argument (snd later))) (skipn (S stage) earlier) &&
    (negb (pipeline_binds argument [output]) && true))=true).
 rewrite Readonly;cbn.
 rewrite Bool.andb_true_r;exact Given.
Qed.

Fixpoint mixed_pipeline_declarations_checkb target (earlier:list(bool*list source_pipeline_argument))
    (components:list(source_mixed_pipeline_component target)) : bool :=
  match components with
  | []=>true
  | component::rest=>
    let bindings:=pipeline_arguments _ (mixed_pipeline_component component) in
    match mixed_pipeline_policy component with
    | PipelineExactPolicy=>mixed_pipeline_declarations_checkb target (earlier++[(true,bindings)]) rest
    | PipelineTf32Policy producers=>source_tf32_mma_policy_targetb target &&
      negb (t3_pipeline_requestedb target (mixed_pipeline_component component)) &&
      match tc_pipeline_plan target (mixed_pipeline_component component) with
      | Some (_,recipe)=>tc_producers_checkb earlier bindings producers recipe &&
          mixed_pipeline_declarations_checkb target (earlier++[(false,budget_output_bindings bindings (tcr_output_position recipe))]) rest
      | None=>match sg_pipeline_plan target (mixed_pipeline_component component) with
        | Some (_,recipe)=>sg_producers_checkb earlier bindings producers recipe &&
            mixed_pipeline_declarations_checkb target (earlier++[(false,budget_output_bindings bindings (gpos_c (gmr_positions recipe)))]) rest
        | None=>match tg_pipeline_plan target (mixed_pipeline_component component) with
          | Some (_,recipe)=>tg_producers_checkb earlier bindings producers recipe &&
              mixed_pipeline_declarations_checkb target (earlier++[(false,budget_output_bindings bindings (tgr_output_position recipe))]) rest
          | None=>match tq_pipeline_plan target (mixed_pipeline_component component) with
            | Some (_,recipe)=>tq_producers_checkb earlier bindings producers recipe &&
                mixed_pipeline_declarations_checkb target (earlier++[(false,budget_output_bindings bindings (tqr_output_position recipe))]) rest
            | None=>match tqe_pipeline_plan target (mixed_pipeline_component component) with
              | Some (_,recipe)=>tqe_producers_checkb earlier bindings producers recipe &&
                  mixed_pipeline_declarations_checkb target
                    (earlier++[(false,budget_output_bindings bindings (tqr_output_position (tqer_phase recipe)))]) rest
              | None=>match wp_pipeline_plan target (mixed_pipeline_component component) with
                | Some (_,recipe)=>wp_producers_checkb earlier bindings producers recipe &&
                    mixed_pipeline_declarations_checkb target
                      (earlier++[(false,budget_output_bindings bindings (gpos_c (gpr_positions recipe)))]) rest
                | None=>match wc_pipeline_plan target (mixed_pipeline_component component) with
                  | Some (_,recipe)=>tg_producers_checkb earlier bindings producers recipe &&
                      mixed_pipeline_declarations_checkb target
                        (earlier++[(false,budget_output_bindings bindings (tgr_output_position recipe))]) rest
                  | None=>match wpi_pipeline_plan target (mixed_pipeline_component component) with
                    | Some (_,recipe)=>sg_producers_checkb earlier bindings producers recipe &&
                        mixed_pipeline_declarations_checkb target
                          (earlier++[(false,budget_output_bindings bindings (gpos_c (gmr_positions recipe)))]) rest
                    | None=>match wce_pipeline_plan target (mixed_pipeline_component component) with
                      | Some (_,recipe)=>tre_producers_checkb earlier bindings producers recipe &&
                          mixed_pipeline_declarations_checkb target
                            (earlier++[(false,budget_output_bindings bindings (tgr_output_position (tger_conv recipe)))]) rest
                      | None=>match wcm_pipeline_plan target (mixed_pipeline_component component) with
                        | Some (_,r)=>wcm_producers_checkb earlier bindings producers r &&
                            mixed_pipeline_declarations_checkb target
                              (earlier++[(false,budget_output_bindings bindings (wcm_output_position r))]) rest
                        | None=>match wpe_pipeline_plan target (mixed_pipeline_component component) with
                          | Some (_,recipe)=>wpe_producers_checkb earlier bindings producers recipe &&
                              mixed_pipeline_declarations_checkb target
                                (earlier++[(false,budget_output_bindings bindings (gpos_c (gpr_positions (gper_gemm recipe))))])
                                rest
                          | None=>match wci_pipeline_plan target (mixed_pipeline_component component) with
                            | Some (_,ir)=>tre_producers_checkb earlier bindings producers (wcir_ep ir) &&
                                mixed_pipeline_declarations_checkb target
                                  (earlier++[(false,budget_output_bindings bindings (tgr_output_position (tger_conv (wcir_ep ir))))]) rest
                            | None=>match wcmm_pipeline_plan target (mixed_pipeline_component component) with
                              | Some (_,r)=>wcmm_producers_checkb earlier bindings producers r &&
                                  mixed_pipeline_declarations_checkb target
                                    (earlier++[(false,budget_output_bindings bindings (wcmm_output_position r))]) rest
                              | None=>match ww_pipeline_plan target (mixed_pipeline_component component) with
                                | Some (_,recipe)=>sg_producers_checkb earlier bindings producers recipe &&
                                    mixed_pipeline_declarations_checkb target
                                      (earlier++[(false,budget_output_bindings bindings (gpos_c (gmr_positions recipe)))]) rest
                                | None=>match vps_pipeline_plan target (mixed_pipeline_component component) with
                                  | Some (_,slice)=>vps_producers_checkb earlier bindings producers slice &&
                                    mixed_pipeline_declarations_checkb target
                                      (earlier++[(false,budget_output_bindings bindings (vps_output slice))]) rest
                                  | None=>false end end end end end end end end end end end end end end end
    | PipelineTf32PremisedPolicy producers premises=>source_tf32_mma_policy_targetb target &&
      if t3_pipeline_requestedb target (mixed_pipeline_component component) then
        match t3_pipeline_plan target (mixed_pipeline_component component) premises with
        | Some (_,recipe)=>tg_producers_checkb earlier bindings producers recipe &&
            mixed_pipeline_declarations_checkb target (earlier++[(false,budget_output_bindings bindings (tgr_output_position recipe))]) rest
        | None=>false end
      else match tr_pipeline_plan target (mixed_pipeline_component component) premises with
      | Some (_,recipe)=>tg_producers_checkb earlier bindings producers recipe &&
          mixed_pipeline_declarations_checkb target (earlier++[(false,budget_output_bindings bindings (tgr_output_position recipe))]) rest
      | None=>match tn_pipeline_plan target (mixed_pipeline_component component) premises with
        | Some (_,recipe)=>tg_producers_checkb earlier bindings producers recipe &&
            mixed_pipeline_declarations_checkb target (earlier++[(false,budget_output_bindings bindings (tgr_output_position recipe))]) rest
        | None=>match tre_pipeline_plan target (mixed_pipeline_component component) premises with
          | Some (_,recipe)=>tre_producers_checkb earlier bindings producers recipe &&
              mixed_pipeline_declarations_checkb target
                (earlier++[(false,budget_output_bindings bindings (tgr_output_position (tger_conv recipe)))]) rest
          | None=>match tri_pipeline_plan target (mixed_pipeline_component component) premises with
            | Some (_,recipe)=>tre_producers_checkb earlier bindings producers (tgir_epilogue recipe) &&
                mixed_pipeline_declarations_checkb target
                  (earlier++[(false,budget_output_bindings bindings (tgr_output_position (tger_conv (tgir_epilogue recipe))))])
                  rest
            | None=>match tmf_pipeline_plan target (mixed_pipeline_component component) premises with
              | Some (_,recipe)=>sg_producers_checkb earlier bindings producers recipe &&
                  mixed_pipeline_declarations_checkb target
                    (earlier++[(false,budget_output_bindings bindings (gpos_c (gmr_positions recipe)))]) rest
              | None=>match tmef_pipeline_plan target (mixed_pipeline_component component) premises with
                | Some (_,recipe)=>tmef_producers_checkb earlier bindings producers recipe &&
                    mixed_pipeline_declarations_checkb target
                      (earlier++[(false,budget_output_bindings bindings (gpos_c (gmr_positions (ger_gemm recipe))))]) rest
                | None=>false end end end end end end
    | PipelineTf32FlaggedPolicy producers flags=>source_tf32_mma_policy_targetb target &&
      negb (t3_pipeline_requestedb target (mixed_pipeline_component component)) &&
      match tp_pipeline_plan target (mixed_pipeline_component component) with
      | Some (plan,recipe)=>tp_flags_checkb flags plan recipe && tg_producers_checkb earlier bindings producers recipe &&
          mixed_pipeline_declarations_checkb target (earlier++[(false,budget_output_bindings bindings (tgr_output_position recipe))]) rest
      | None=>false end
    | PipelineTf32PartialsPolicy producers premises grid=>source_tf32_mma_policy_targetb target &&
      match tmp_pipeline_plan target (mixed_pipeline_component component) premises grid with
      | Some (_,recipe)=>tmp_producers_checkb earlier bindings producers recipe && tmp_partials_apartb bindings recipe &&
          mixed_pipeline_declarations_checkb target
            (earlier++[(false,budget_output_bindings2 bindings (gpos_c (tmpr_positions recipe)) (tmpr_partials_position recipe))])
            rest
      | None=>false end end end.
(** The pre-split [wgmma] plan of a mixed component when the checker takes the pre-split branch for it: a
    [PipelineTf32Policy] stage that no earlier branch admits. *)
Definition mixed_pipeline_wp_plan target (component:source_mixed_pipeline_component target) : option (wp_print_plan*gps_recipe) :=
  match mixed_pipeline_policy component with
  | PipelineTf32Policy _=>
    let c:=mixed_pipeline_component component in
    if t3_pipeline_requestedb target c then None else
    match tc_pipeline_plan target c,sg_pipeline_plan target c,tg_pipeline_plan target c,tq_pipeline_plan target c,
      tqe_pipeline_plan target c with
    | None,None,None,None,None=>wp_pipeline_plan target c
    | _,_,_,_,_=>None end
  | _=>None end.
Theorem mixed_pipeline_wp_plan_some : forall target component plan recipe,
  mixed_pipeline_wp_plan target component=Some (plan,recipe) ->
  let c:=mixed_pipeline_component component in
  (exists producers,mixed_pipeline_policy component=PipelineTf32Policy producers) /\
  t3_pipeline_requestedb target c=false /\ tc_pipeline_plan target c=None /\ sg_pipeline_plan target c=None /\
  tg_pipeline_plan target c=None /\ tq_pipeline_plan target c=None /\ tqe_pipeline_plan target c=None /\
  wp_pipeline_plan target c=Some (plan,recipe).
Proof.
  intros target component plan recipe Planned c;unfold mixed_pipeline_wp_plan in Planned;fold c in Planned.
  destruct (mixed_pipeline_policy component) as [|producers|producers premises|producers flags|producers premises grid];try discriminate.
  destruct (t3_pipeline_requestedb target c);[discriminate|].
  destruct (tc_pipeline_plan target c),(sg_pipeline_plan target c),(tg_pipeline_plan target c),(tq_pipeline_plan target c),
    (tqe_pipeline_plan target c);try discriminate.
  repeat split;[exists producers;reflexivity|exact Planned].
Qed.
(** The direct [wgmma] convolution plan of a mixed component when the checker takes the [wgmma] convolution branch
    for it: a [PipelineTf32Policy] stage that no earlier branch, the pre-split one included, admits. *)
Definition mixed_pipeline_wc_plan target (component:source_mixed_pipeline_component target) : option (wc_print_plan*tg_recipe) :=
  match mixed_pipeline_policy component with
  | PipelineTf32Policy _=>
    let c:=mixed_pipeline_component component in
    if t3_pipeline_requestedb target c then None else
    match tc_pipeline_plan target c,sg_pipeline_plan target c,tg_pipeline_plan target c,tq_pipeline_plan target c,
      tqe_pipeline_plan target c,wp_pipeline_plan target c with
    | None,None,None,None,None,None=>wc_pipeline_plan target c
    | _,_,_,_,_,_=>None end
  | _=>None end.
Theorem mixed_pipeline_wc_plan_some : forall target component plan recipe,
  mixed_pipeline_wc_plan target component=Some (plan,recipe) ->
  let c:=mixed_pipeline_component component in
  (exists producers,mixed_pipeline_policy component=PipelineTf32Policy producers) /\
  t3_pipeline_requestedb target c=false /\ tc_pipeline_plan target c=None /\ sg_pipeline_plan target c=None /\
  tg_pipeline_plan target c=None /\ tq_pipeline_plan target c=None /\ tqe_pipeline_plan target c=None /\
  wp_pipeline_plan target c=None /\ wc_pipeline_plan target c=Some (plan,recipe).
Proof.
  intros target component plan recipe Planned c;unfold mixed_pipeline_wc_plan in Planned;fold c in Planned.
  destruct (mixed_pipeline_policy component) as [|producers|producers premises|producers flags|producers premises grid];try discriminate.
  destruct (t3_pipeline_requestedb target c);[discriminate|].
  destruct (tc_pipeline_plan target c),(sg_pipeline_plan target c),(tg_pipeline_plan target c),(tq_pipeline_plan target c),
    (tqe_pipeline_plan target c),(wp_pipeline_plan target c);try discriminate.
  repeat split;[exists producers;reflexivity|exact Planned].
Qed.
(** The in-kernel pre-split plan of a mixed component when the checker takes its branch: a [PipelineTf32Policy]
    stage that no earlier branch, the pre-split and [wgmma] convolution ones included, admits. *)
Definition mixed_pipeline_wpi_plan target (component:source_mixed_pipeline_component target) : option (wpi_print_plan*gm_recipe) :=
  match mixed_pipeline_policy component with
  | PipelineTf32Policy _=>
    let c:=mixed_pipeline_component component in
    if t3_pipeline_requestedb target c then None else
    match tc_pipeline_plan target c,sg_pipeline_plan target c,tg_pipeline_plan target c,tq_pipeline_plan target c,
      tqe_pipeline_plan target c,wp_pipeline_plan target c,wc_pipeline_plan target c with
    | None,None,None,None,None,None,None=>wpi_pipeline_plan target c
    | _,_,_,_,_,_,_=>None end
  | _=>None end.
Theorem mixed_pipeline_wpi_plan_some : forall target component plan recipe,
  mixed_pipeline_wpi_plan target component=Some (plan,recipe) ->
  let c:=mixed_pipeline_component component in
  (exists producers,mixed_pipeline_policy component=PipelineTf32Policy producers) /\
  t3_pipeline_requestedb target c=false /\ tc_pipeline_plan target c=None /\ sg_pipeline_plan target c=None /\
  tg_pipeline_plan target c=None /\ tq_pipeline_plan target c=None /\ tqe_pipeline_plan target c=None /\
  wp_pipeline_plan target c=None /\ wc_pipeline_plan target c=None /\ wpi_pipeline_plan target c=Some (plan,recipe).
Proof.
  intros target component plan recipe Planned c;unfold mixed_pipeline_wpi_plan in Planned;fold c in Planned.
  destruct (mixed_pipeline_policy component) as [|producers|producers premises|producers flags|producers premises grid];try discriminate.
  destruct (t3_pipeline_requestedb target c);[discriminate|].
  destruct (tc_pipeline_plan target c),(sg_pipeline_plan target c),(tg_pipeline_plan target c),(tq_pipeline_plan target c),
    (tqe_pipeline_plan target c),(wp_pipeline_plan target c),(wc_pipeline_plan target c);try discriminate.
  repeat split;[exists producers;reflexivity|exact Planned].
Qed.
(** The fused-epilogue [wgmma] convolution plan of a mixed component when the checker takes its branch: a
    [PipelineTf32Policy] stage that no earlier branch, the three other [wgmma] ones included, admits. *)
Definition mixed_pipeline_wce_plan target (component:source_mixed_pipeline_component target) :
    option (wce_print_plan*tge_recipe) :=
  match mixed_pipeline_policy component with
  | PipelineTf32Policy _=>
    let c:=mixed_pipeline_component component in
    if t3_pipeline_requestedb target c then None else
    match tc_pipeline_plan target c,sg_pipeline_plan target c,tg_pipeline_plan target c,tq_pipeline_plan target c,
      tqe_pipeline_plan target c,wp_pipeline_plan target c,wc_pipeline_plan target c,wpi_pipeline_plan target c with
    | None,None,None,None,None,None,None,None=>wce_pipeline_plan target c
    | _,_,_,_,_,_,_,_=>None end
  | _=>None end.
Theorem mixed_pipeline_wce_plan_some : forall target component plan recipe,
  mixed_pipeline_wce_plan target component=Some (plan,recipe) ->
  let c:=mixed_pipeline_component component in
  (exists producers,mixed_pipeline_policy component=PipelineTf32Policy producers) /\
  t3_pipeline_requestedb target c=false /\ tc_pipeline_plan target c=None /\ sg_pipeline_plan target c=None /\
  tg_pipeline_plan target c=None /\ tq_pipeline_plan target c=None /\ tqe_pipeline_plan target c=None /\
  wp_pipeline_plan target c=None /\ wc_pipeline_plan target c=None /\ wpi_pipeline_plan target c=None /\
  wce_pipeline_plan target c=Some (plan,recipe).
Proof.
  intros target component plan recipe Planned c;unfold mixed_pipeline_wce_plan in Planned;fold c in Planned.
  destruct (mixed_pipeline_policy component) as [|producers|producers premises|producers flags|producers premises grid];try discriminate.
  destruct (t3_pipeline_requestedb target c);[discriminate|].
  destruct (tc_pipeline_plan target c),(sg_pipeline_plan target c),(tg_pipeline_plan target c),(tq_pipeline_plan target c),
    (tqe_pipeline_plan target c),(wp_pipeline_plan target c),(wc_pipeline_plan target c),(wpi_pipeline_plan target c);
    try discriminate.
  repeat split;[exists producers;reflexivity|exact Planned].
Qed.
Theorem mixed_pipeline_wce_plan_without_wgmma : forall target component,
  wp_pipeline_targetb target=false -> mixed_pipeline_wce_plan target component=None.
Proof.
  intros target component Incapable;unfold mixed_pipeline_wce_plan.
  destruct (mixed_pipeline_policy component);[reflexivity| |reflexivity|reflexivity|reflexivity].
  destruct (t3_pipeline_requestedb _ _);[reflexivity|].
  set (c:=mixed_pipeline_component component).
  destruct (tc_pipeline_plan target c),(sg_pipeline_plan target c),(tg_pipeline_plan target c),(tq_pipeline_plan target c),
    (tqe_pipeline_plan target c),(wp_pipeline_plan target c),(wc_pipeline_plan target c),(wpi_pipeline_plan target c);
    try reflexivity.
  apply wce_pipeline_plan_without_wgmma;exact Incapable.
Qed.
Definition mixed_pipeline_wcm_plan target (component:source_mixed_pipeline_component target) :
    option (wcm_print_plan*wcm_recipe) :=
  match mixed_pipeline_policy component with
  | PipelineTf32Policy _=>
    let c:=mixed_pipeline_component component in
    if t3_pipeline_requestedb target c then None else
    match tc_pipeline_plan target c,sg_pipeline_plan target c,tg_pipeline_plan target c,tq_pipeline_plan target c,
      tqe_pipeline_plan target c,wp_pipeline_plan target c,wc_pipeline_plan target c,wpi_pipeline_plan target c,wce_pipeline_plan target c with
    | None,None,None,None,None,None,None,None,None=>wcm_pipeline_plan target c
    | _,_,_,_,_,_,_,_,_=>None end
  | _=>None end.
Theorem mixed_pipeline_wcm_plan_some : forall target component plan recipe,
  mixed_pipeline_wcm_plan target component=Some (plan,recipe) ->
  let c:=mixed_pipeline_component component in
  (exists producers,mixed_pipeline_policy component=PipelineTf32Policy producers) /\
  t3_pipeline_requestedb target c=false /\ tc_pipeline_plan target c=None /\ sg_pipeline_plan target c=None /\
  tg_pipeline_plan target c=None /\ tq_pipeline_plan target c=None /\ tqe_pipeline_plan target c=None /\
  wp_pipeline_plan target c=None /\ wc_pipeline_plan target c=None /\ wpi_pipeline_plan target c=None /\
  wce_pipeline_plan target c=None /\ wcm_pipeline_plan target c=Some (plan,recipe).
Proof.
  intros target component plan recipe Planned c;unfold mixed_pipeline_wcm_plan in Planned;fold c in Planned.
  destruct (mixed_pipeline_policy component) as [|producers|producers premises|producers flags|producers premises grid];try discriminate.
  destruct (t3_pipeline_requestedb target c);[discriminate|].
  destruct (tc_pipeline_plan target c),(sg_pipeline_plan target c),(tg_pipeline_plan target c),(tq_pipeline_plan target c),
    (tqe_pipeline_plan target c),(wp_pipeline_plan target c),(wc_pipeline_plan target c),(wpi_pipeline_plan target c),(wce_pipeline_plan target c);
    try discriminate.
  repeat split;[exists producers;reflexivity|exact Planned].
Qed.
Theorem mixed_pipeline_wcm_plan_without_wgmma : forall target component,
  wp_pipeline_targetb target=false -> mixed_pipeline_wcm_plan target component=None.
Proof.
  intros target component Incapable;unfold mixed_pipeline_wcm_plan.
  destruct (mixed_pipeline_policy component);[reflexivity| |reflexivity|reflexivity|reflexivity].
  destruct (t3_pipeline_requestedb _ _);[reflexivity|].
  set (c:=mixed_pipeline_component component).
  destruct (tc_pipeline_plan target c),(sg_pipeline_plan target c),(tg_pipeline_plan target c),(tq_pipeline_plan target c),
    (tqe_pipeline_plan target c),(wp_pipeline_plan target c),(wc_pipeline_plan target c),(wpi_pipeline_plan target c),(wce_pipeline_plan target c);
    try reflexivity.
  unfold wcm_pipeline_plan;rewrite Incapable;reflexivity.
Qed.
(** The fused-epilogue pre-split plan of a mixed component when the checker takes its branch (#1013): a
    [PipelineTf32Policy] stage that no earlier branch, the five other [wgmma] ones included, admits. *)
Definition mixed_pipeline_wpe_plan target (component:source_mixed_pipeline_component target) :
    option (wpe_print_plan*gpe_recipe) :=
  match mixed_pipeline_policy component with
  | PipelineTf32Policy _=>
    let c:=mixed_pipeline_component component in
    if t3_pipeline_requestedb target c then None else
    match tc_pipeline_plan target c,sg_pipeline_plan target c,tg_pipeline_plan target c,tq_pipeline_plan target c,
      tqe_pipeline_plan target c,wp_pipeline_plan target c,wc_pipeline_plan target c,wpi_pipeline_plan target c,
      wce_pipeline_plan target c,wcm_pipeline_plan target c with
    | None,None,None,None,None,None,None,None,None,None=>wpe_pipeline_plan target c
    | _,_,_,_,_,_,_,_,_,_=>None end
  | _=>None end.
Theorem mixed_pipeline_wpe_plan_some : forall target component plan recipe,
  mixed_pipeline_wpe_plan target component=Some (plan,recipe) ->
  let c:=mixed_pipeline_component component in
  (exists producers,mixed_pipeline_policy component=PipelineTf32Policy producers) /\
  t3_pipeline_requestedb target c=false /\ tc_pipeline_plan target c=None /\ sg_pipeline_plan target c=None /\
  tg_pipeline_plan target c=None /\ tq_pipeline_plan target c=None /\ tqe_pipeline_plan target c=None /\
  wp_pipeline_plan target c=None /\ wc_pipeline_plan target c=None /\ wpi_pipeline_plan target c=None /\
  wce_pipeline_plan target c=None /\ wcm_pipeline_plan target c=None /\ wpe_pipeline_plan target c=Some (plan,recipe).
Proof.
  intros target component plan recipe Planned c;unfold mixed_pipeline_wpe_plan in Planned;fold c in Planned.
  destruct (mixed_pipeline_policy component) as [|producers|producers premises|producers flags|producers premises grid];try discriminate.
  destruct (t3_pipeline_requestedb target c);[discriminate|].
  destruct (tc_pipeline_plan target c),(sg_pipeline_plan target c),(tg_pipeline_plan target c),(tq_pipeline_plan target c),
    (tqe_pipeline_plan target c),(wp_pipeline_plan target c),(wc_pipeline_plan target c),(wpi_pipeline_plan target c),
    (wce_pipeline_plan target c),(wcm_pipeline_plan target c);try discriminate.
  repeat split;[exists producers;reflexivity|exact Planned].
Qed.
Theorem mixed_pipeline_wpe_plan_without_wgmma : forall target component,
  wp_pipeline_targetb target=false -> mixed_pipeline_wpe_plan target component=None.
Proof.
  intros target component Incapable;unfold mixed_pipeline_wpe_plan.
  destruct (mixed_pipeline_policy component);[reflexivity| |reflexivity|reflexivity|reflexivity].
  destruct (t3_pipeline_requestedb _ _);[reflexivity|].
  set (c:=mixed_pipeline_component component).
  destruct (tc_pipeline_plan target c),(sg_pipeline_plan target c),(tg_pipeline_plan target c),(tq_pipeline_plan target c),
    (tqe_pipeline_plan target c),(wp_pipeline_plan target c),(wc_pipeline_plan target c),(wpi_pipeline_plan target c),
    (wce_pipeline_plan target c),(wcm_pipeline_plan target c);try reflexivity.
  apply wpe_pipeline_plan_without_wgmma;exact Incapable.
Qed.
Definition mixed_pipeline_wci_plan target (component:source_mixed_pipeline_component target) :
    option (wci_print_plan*wci_recipe) :=
  match mixed_pipeline_policy component with
  | PipelineTf32Policy _=>
    let c:=mixed_pipeline_component component in
    if t3_pipeline_requestedb target c then None else
    match tc_pipeline_plan target c,sg_pipeline_plan target c,tg_pipeline_plan target c,tq_pipeline_plan target c,
      tqe_pipeline_plan target c,wp_pipeline_plan target c,wc_pipeline_plan target c,wpi_pipeline_plan target c,
      wce_pipeline_plan target c,wcm_pipeline_plan target c,wpe_pipeline_plan target c with
    | None,None,None,None,None,None,None,None,None,None,None=>wci_pipeline_plan target c
    | _,_,_,_,_,_,_,_,_,_,_=>None end
  | _=>None end.
Theorem mixed_pipeline_wci_plan_some : forall target component plan recipe,
  mixed_pipeline_wci_plan target component=Some (plan,recipe) ->
  let c:=mixed_pipeline_component component in
  (exists producers,mixed_pipeline_policy component=PipelineTf32Policy producers) /\
  t3_pipeline_requestedb target c=false /\ tc_pipeline_plan target c=None /\ sg_pipeline_plan target c=None /\
  tg_pipeline_plan target c=None /\ tq_pipeline_plan target c=None /\ tqe_pipeline_plan target c=None /\
  wp_pipeline_plan target c=None /\ wc_pipeline_plan target c=None /\ wpi_pipeline_plan target c=None /\
  wce_pipeline_plan target c=None /\ wcm_pipeline_plan target c=None /\ wpe_pipeline_plan target c=None /\
  wci_pipeline_plan target c=Some (plan,recipe).
Proof.
  intros target component plan recipe Planned c;unfold mixed_pipeline_wci_plan in Planned;fold c in Planned.
  destruct (mixed_pipeline_policy component) as [|producers|producers premises|producers flags|producers premises grid];try discriminate.
  destruct (t3_pipeline_requestedb target c);[discriminate|].
  destruct (tc_pipeline_plan target c),(sg_pipeline_plan target c),(tg_pipeline_plan target c),(tq_pipeline_plan target c),
    (tqe_pipeline_plan target c),(wp_pipeline_plan target c),(wc_pipeline_plan target c),(wpi_pipeline_plan target c),
    (wce_pipeline_plan target c),(wcm_pipeline_plan target c),(wpe_pipeline_plan target c);try discriminate.
  repeat split;[exists producers;reflexivity|exact Planned].
Qed.
Theorem mixed_pipeline_wci_plan_without_wgmma : forall target component,
  wp_pipeline_targetb target=false -> mixed_pipeline_wci_plan target component=None.
Proof.
  intros target component Incapable;unfold mixed_pipeline_wci_plan.
  destruct (mixed_pipeline_policy component);[reflexivity| |reflexivity|reflexivity|reflexivity].
  destruct (t3_pipeline_requestedb _ _);[reflexivity|].
  set (c:=mixed_pipeline_component component).
  destruct (tc_pipeline_plan target c),(sg_pipeline_plan target c),(tg_pipeline_plan target c),(tq_pipeline_plan target c),
    (tqe_pipeline_plan target c),(wp_pipeline_plan target c),(wc_pipeline_plan target c),(wpi_pipeline_plan target c),
    (wce_pipeline_plan target c),(wcm_pipeline_plan target c),(wpe_pipeline_plan target c);try reflexivity.
  unfold wci_pipeline_plan;rewrite Incapable;reflexivity.
Qed.
Definition mixed_pipeline_wcmm_plan target (component:source_mixed_pipeline_component target) :
    option (wcmm_print_plan*wcmm_recipe) :=
  match mixed_pipeline_policy component with
  | PipelineTf32Policy _=>
    let c:=mixed_pipeline_component component in
    if t3_pipeline_requestedb target c then None else
    match tc_pipeline_plan target c,sg_pipeline_plan target c,tg_pipeline_plan target c,tq_pipeline_plan target c,
      tqe_pipeline_plan target c,wp_pipeline_plan target c,wc_pipeline_plan target c,wpi_pipeline_plan target c,
      wce_pipeline_plan target c,wcm_pipeline_plan target c,wpe_pipeline_plan target c,wci_pipeline_plan target c with
    | None,None,None,None,None,None,None,None,None,None,None,None=>wcmm_pipeline_plan target c
    | _,_,_,_,_,_,_,_,_,_,_,_=>None end
  | _=>None end.
Theorem mixed_pipeline_wcmm_plan_some : forall target component plan recipe,
  mixed_pipeline_wcmm_plan target component=Some (plan,recipe) ->
  let c:=mixed_pipeline_component component in
  (exists producers,mixed_pipeline_policy component=PipelineTf32Policy producers) /\
  t3_pipeline_requestedb target c=false /\ tc_pipeline_plan target c=None /\ sg_pipeline_plan target c=None /\
  tg_pipeline_plan target c=None /\ tq_pipeline_plan target c=None /\ tqe_pipeline_plan target c=None /\
  wp_pipeline_plan target c=None /\ wc_pipeline_plan target c=None /\ wpi_pipeline_plan target c=None /\
  wce_pipeline_plan target c=None /\ wcm_pipeline_plan target c=None /\ wpe_pipeline_plan target c=None /\
  wci_pipeline_plan target c=None /\ wcmm_pipeline_plan target c=Some (plan,recipe).
Proof.
  intros target component plan recipe Planned c;unfold mixed_pipeline_wcmm_plan in Planned;fold c in Planned.
  destruct (mixed_pipeline_policy component) as [|producers|producers premises|producers flags|producers premises grid];try discriminate.
  destruct (t3_pipeline_requestedb target c);[discriminate|].
  destruct (tc_pipeline_plan target c),(sg_pipeline_plan target c),(tg_pipeline_plan target c),(tq_pipeline_plan target c),
    (tqe_pipeline_plan target c),(wp_pipeline_plan target c),(wc_pipeline_plan target c),(wpi_pipeline_plan target c),
    (wce_pipeline_plan target c),(wcm_pipeline_plan target c),(wpe_pipeline_plan target c),(wci_pipeline_plan target c);
    try discriminate.
  repeat split;[exists producers;reflexivity|exact Planned].
Qed.
Theorem mixed_pipeline_wcmm_plan_without_wgmma : forall target component,
  wp_pipeline_targetb target=false -> mixed_pipeline_wcmm_plan target component=None.
Proof.
  intros target component Incapable;unfold mixed_pipeline_wcmm_plan.
  destruct (mixed_pipeline_policy component);[reflexivity| |reflexivity|reflexivity|reflexivity].
  destruct (t3_pipeline_requestedb _ _);[reflexivity|].
  set (c:=mixed_pipeline_component component).
  destruct (tc_pipeline_plan target c),(sg_pipeline_plan target c),(tg_pipeline_plan target c),(tq_pipeline_plan target c),
    (tqe_pipeline_plan target c),(wp_pipeline_plan target c),(wc_pipeline_plan target c),(wpi_pipeline_plan target c),
    (wce_pipeline_plan target c),(wcm_pipeline_plan target c),(wpe_pipeline_plan target c),(wci_pipeline_plan target c);
    try reflexivity.
  unfold wcmm_pipeline_plan;rewrite Incapable;reflexivity.
Qed.
Definition mixed_pipeline_ww_plan target (component:source_mixed_pipeline_component target) :
    option (ww_print_plan*gm_recipe) :=
  match mixed_pipeline_policy component with
  | PipelineTf32Policy _=>
    let c:=mixed_pipeline_component component in
    if t3_pipeline_requestedb target c then None else
    match tc_pipeline_plan target c,sg_pipeline_plan target c,tg_pipeline_plan target c,tq_pipeline_plan target c,
      tqe_pipeline_plan target c,wp_pipeline_plan target c,wc_pipeline_plan target c,wpi_pipeline_plan target c,
      wce_pipeline_plan target c,wcm_pipeline_plan target c,wpe_pipeline_plan target c,wci_pipeline_plan target c,
      wcmm_pipeline_plan target c with
    | None,None,None,None,None,None,None,None,None,None,None,None,None=>ww_pipeline_plan target c
    | _,_,_,_,_,_,_,_,_,_,_,_,_=>None end
  | _=>None end.
Theorem mixed_pipeline_ww_plan_some : forall target component plan recipe,
  mixed_pipeline_ww_plan target component=Some (plan,recipe) ->
  let c:=mixed_pipeline_component component in
  (exists producers,mixed_pipeline_policy component=PipelineTf32Policy producers) /\
  t3_pipeline_requestedb target c=false /\ tc_pipeline_plan target c=None /\ sg_pipeline_plan target c=None /\
  tg_pipeline_plan target c=None /\ tq_pipeline_plan target c=None /\ tqe_pipeline_plan target c=None /\
  wp_pipeline_plan target c=None /\ wc_pipeline_plan target c=None /\ wpi_pipeline_plan target c=None /\
  wce_pipeline_plan target c=None /\ wcm_pipeline_plan target c=None /\ wpe_pipeline_plan target c=None /\
  wci_pipeline_plan target c=None /\ wcmm_pipeline_plan target c=None /\ ww_pipeline_plan target c=Some (plan,recipe).
Proof.
  intros target component plan recipe Planned c;unfold mixed_pipeline_ww_plan in Planned;fold c in Planned.
  destruct (mixed_pipeline_policy component) as [|producers|producers premises|producers flags|producers premises grid];try discriminate.
  destruct (t3_pipeline_requestedb target c);[discriminate|].
  destruct (tc_pipeline_plan target c),(sg_pipeline_plan target c),(tg_pipeline_plan target c),(tq_pipeline_plan target c),
    (tqe_pipeline_plan target c),(wp_pipeline_plan target c),(wc_pipeline_plan target c),(wpi_pipeline_plan target c),
    (wce_pipeline_plan target c),(wcm_pipeline_plan target c),(wpe_pipeline_plan target c),(wci_pipeline_plan target c),
    (wcmm_pipeline_plan target c);try discriminate.
  repeat split;[exists producers;reflexivity|exact Planned].
Qed.
Theorem mixed_pipeline_ww_plan_without_wgmma : forall target component,
  wp_pipeline_targetb target=false -> mixed_pipeline_ww_plan target component=None.
Proof.
  intros target component Incapable;unfold mixed_pipeline_ww_plan.
  destruct (mixed_pipeline_policy component);[reflexivity| |reflexivity|reflexivity|reflexivity].
  destruct (t3_pipeline_requestedb _ _);[reflexivity|].
  set (c:=mixed_pipeline_component component).
  destruct (tc_pipeline_plan target c),(sg_pipeline_plan target c),(tg_pipeline_plan target c),(tq_pipeline_plan target c),
    (tqe_pipeline_plan target c),(wp_pipeline_plan target c),(wc_pipeline_plan target c),(wpi_pipeline_plan target c),
    (wce_pipeline_plan target c),(wcm_pipeline_plan target c),(wpe_pipeline_plan target c),(wci_pipeline_plan target c),
    (wcmm_pipeline_plan target c);try reflexivity.
  apply ww_pipeline_plan_without_wgmma;exact Incapable.
Qed.
Theorem mixed_pipeline_wpi_plan_without_wgmma : forall target component,
  wp_pipeline_targetb target=false -> mixed_pipeline_wpi_plan target component=None.
Proof.
  intros target component Incapable;unfold mixed_pipeline_wpi_plan.
  destruct (mixed_pipeline_policy component);[reflexivity| |reflexivity|reflexivity|reflexivity].
  destruct (t3_pipeline_requestedb _ _);[reflexivity|].
  set (c:=mixed_pipeline_component component).
  destruct (tc_pipeline_plan target c),(sg_pipeline_plan target c),(tg_pipeline_plan target c),(tq_pipeline_plan target c),
    (tqe_pipeline_plan target c),(wp_pipeline_plan target c),(wc_pipeline_plan target c);try reflexivity.
  apply wpi_pipeline_plan_without_wgmma;exact Incapable.
Qed.
(** A component with the in-kernel pre-split plan has neither of the two other [wgmma] plans. *)
Theorem mixed_pipeline_wpi_plan_disjoint : forall target component plan recipe,
  mixed_pipeline_wpi_plan target component=Some (plan,recipe) ->
  mixed_pipeline_wp_plan target component=None /\ mixed_pipeline_wc_plan target component=None.
Proof.
  intros target component plan recipe Planned.
  destruct (mixed_pipeline_wpi_plan_some _ _ _ _ Planned) as [[producers Policy] [NoThree [NoTc [NoSg [NoTg [NoTq [NoTqe
    [NoWp [NoWc _]]]]]]]]].
  unfold mixed_pipeline_wp_plan,mixed_pipeline_wc_plan;rewrite Policy,NoThree,NoTc,NoSg,NoTg,NoTq,NoTqe,NoWp,NoWc;split;reflexivity.
Qed.
(** A component has at most one of the two [wgmma] plans. *)
Theorem mixed_pipeline_wgmma_plans_disjoint : forall target component,
  mixed_pipeline_wp_plan target component=None \/ mixed_pipeline_wc_plan target component=None.
Proof.
  intros target component;unfold mixed_pipeline_wp_plan,mixed_pipeline_wc_plan.
  destruct (mixed_pipeline_policy component);[left;reflexivity| |left;reflexivity|left;reflexivity|left;reflexivity].
  destruct (t3_pipeline_requestedb _ _);[left;reflexivity|].
  set (c:=mixed_pipeline_component component).
  destruct (tc_pipeline_plan target c),(sg_pipeline_plan target c),(tg_pipeline_plan target c),(tq_pipeline_plan target c),
    (tqe_pipeline_plan target c),(wp_pipeline_plan target c);try (left;reflexivity);right;reflexivity.
Qed.
Theorem mixed_pipeline_wc_plan_without_wgmma : forall target component,
  wp_pipeline_targetb target=false -> mixed_pipeline_wc_plan target component=None.
Proof.
  intros target component Incapable;unfold mixed_pipeline_wc_plan.
  destruct (mixed_pipeline_policy component);[reflexivity| |reflexivity|reflexivity|reflexivity].
  destruct (t3_pipeline_requestedb _ _);[reflexivity|].
  set (c:=mixed_pipeline_component component).
  destruct (tc_pipeline_plan target c),(sg_pipeline_plan target c),(tg_pipeline_plan target c),(tq_pipeline_plan target c),
    (tqe_pipeline_plan target c),(wp_pipeline_plan target c);try reflexivity.
  apply wc_pipeline_plan_without_wgmma;exact Incapable.
Qed.

Definition mixed_pipeline_vps_plan target (component:source_mixed_pipeline_component target) :
    option (wce_print_plan*vps_recipe) :=
  match mixed_pipeline_policy component with
  | PipelineTf32Policy _=>
    let c:=mixed_pipeline_component component in
    if t3_pipeline_requestedb target c then None else
    match tc_pipeline_plan target c,sg_pipeline_plan target c,tg_pipeline_plan target c,tq_pipeline_plan target c,
      tqe_pipeline_plan target c,wp_pipeline_plan target c,wc_pipeline_plan target c,wpi_pipeline_plan target c,
      wce_pipeline_plan target c,wcm_pipeline_plan target c,wpe_pipeline_plan target c,wci_pipeline_plan target c,
      wcmm_pipeline_plan target c,ww_pipeline_plan target c with
    | None,None,None,None,None,None,None,None,None,None,None,None,None,None=>vps_pipeline_plan target c
    | _,_,_,_,_,_,_,_,_,_,_,_,_,_=>None end
  | _=>None end.

Theorem mixed_pipeline_vps_plan_without_wgmma : forall target component,
  wp_pipeline_targetb target=false -> mixed_pipeline_vps_plan target component=None.
Proof.
  intros target component Incapable;unfold mixed_pipeline_vps_plan.
  destruct (mixed_pipeline_policy component);[reflexivity| |reflexivity|reflexivity|reflexivity].
  destruct (t3_pipeline_requestedb _ _);[reflexivity|].
  set (c:=mixed_pipeline_component component).
  unfold vps_pipeline_plan;rewrite Incapable.
  repeat match goal with |- context [match ?plan with Some _ => _ | None => _ end] =>
    destruct plan;try reflexivity end.
Qed.

Theorem mixed_pipeline_vps_plan_declarations target component plan slice earlier rest :
  mixed_pipeline_vps_plan target component=Some (plan,slice) ->
  mixed_pipeline_declarations_checkb target earlier (component::rest)=true ->
  vps_pipeline_plan target (mixed_pipeline_component component)=Some (plan,slice) /\
  mixed_pipeline_declarations_checkb target
    (earlier++[(false,budget_output_bindings (pipeline_arguments _ (mixed_pipeline_component component)) (vps_output slice))]) rest=true.
Proof.
  intros Selected Check. unfold mixed_pipeline_vps_plan in Selected.
  destruct (mixed_pipeline_policy component) eqn:Policy;try discriminate.
  set (c:=mixed_pipeline_component component) in *.
  destruct (t3_pipeline_requestedb target c) eqn:Three;[discriminate|].
  destruct (tc_pipeline_plan target c) eqn:Tc;[discriminate|].
  destruct (sg_pipeline_plan target c) eqn:Sg;[discriminate|].
  destruct (tg_pipeline_plan target c) eqn:Tg;[discriminate|].
  destruct (tq_pipeline_plan target c) eqn:Tq;[discriminate|].
  destruct (tqe_pipeline_plan target c) eqn:Tqe;[discriminate|].
  destruct (wp_pipeline_plan target c) eqn:Wp;[discriminate|].
  destruct (wc_pipeline_plan target c) eqn:Wc;[discriminate|].
  destruct (wpi_pipeline_plan target c) eqn:Wpi;[discriminate|].
  destruct (wce_pipeline_plan target c) eqn:Wce;[discriminate|].
  destruct (wcm_pipeline_plan target c) eqn:Wcm;[discriminate|].
  destruct (wpe_pipeline_plan target c) eqn:Wpe;[discriminate|].
  destruct (wci_pipeline_plan target c) eqn:Wci;[discriminate|].
  destruct (wcmm_pipeline_plan target c) eqn:Wcmm;[discriminate|].
  destruct (ww_pipeline_plan target c) eqn:Ww;[discriminate|].
  split;[exact Selected|].
  cbn [mixed_pipeline_declarations_checkb] in Check;fold c in Check.
  rewrite Policy,Three,Tc,Sg,Tg,Tq,Tqe,Wp,Wc,Wpi,Wce,Wcm,Wpe,Wci,Wcmm,Ww,Selected in Check.
  repeat rewrite andb_true_iff in Check. tauto.
Qed.
(** Whether a pipeline has a budget stage of the [mma.sync] kernels (every budget stage but the [wgmma] ones). *)
Definition mixed_pipeline_mma_stageb target (component:source_mixed_pipeline_component target) :=
  match mixed_pipeline_policy component with
  | PipelineExactPolicy=>false
  | _=>match mixed_pipeline_wp_plan target component,mixed_pipeline_wc_plan target component,
      mixed_pipeline_wpi_plan target component,mixed_pipeline_wce_plan target component,mixed_pipeline_wcm_plan target component,
      mixed_pipeline_wpe_plan target component,mixed_pipeline_wci_plan target component,
      mixed_pipeline_wcmm_plan target component,mixed_pipeline_ww_plan target component,mixed_pipeline_vps_plan target component with
    | None,None,None,None,None,None,None,None,None,None=>true | _,_,_,_,_,_,_,_,_,_=>false end end.
Theorem mixed_pipeline_wp_plan_without_wgmma : forall target component,
  wp_pipeline_targetb target=false -> mixed_pipeline_wp_plan target component=None.
Proof.
  intros target component Incapable;unfold mixed_pipeline_wp_plan.
  destruct (mixed_pipeline_policy component);[reflexivity| |reflexivity|reflexivity|reflexivity].
  destruct (t3_pipeline_requestedb _ _);[reflexivity|].
  set (c:=mixed_pipeline_component component).
  destruct (tc_pipeline_plan target c),(sg_pipeline_plan target c),(tg_pipeline_plan target c),(tq_pipeline_plan target c),
    (tqe_pipeline_plan target c);try reflexivity.
  apply wp_pipeline_plan_without_wgmma;exact Incapable.
Qed.
Definition mixed_pipeline_has_budget_stage target (components:list(source_mixed_pipeline_component target)) :=
  existsb (fun component=>match mixed_pipeline_policy component with PipelineExactPolicy=>false | _=>true end) components.
(** A mixed pipeline has at least one budget stage; an all-exact pipeline uses
    [source_pipeline_bound_check] unchanged. *)
Definition source_mixed_pipeline_bound_check target (components:list(source_mixed_pipeline_component target))
    values entries (evidence:initialization_evidence entries) :=
  mixed_pipeline_has_budget_stage target components &&
  mixed_pipeline_declarations_checkb target [] components &&
  source_pipeline_bound_check target (map mixed_pipeline_component components) values entries evidence.

Theorem source_mixed_pipeline_bound_check_exact : forall target components values entries evidence,
  source_mixed_pipeline_bound_check target components values entries evidence=true ->
  source_pipeline_bound_check target (map mixed_pipeline_component components) values entries evidence=true.
Proof.
  intros target components values entries evidence Check;unfold source_mixed_pipeline_bound_check in Check.
  apply Bool.andb_true_iff in Check as [_ Check];exact Check.
Qed.
Theorem mixed_pipeline_requires_budget_stage : forall target components values entries evidence,
  mixed_pipeline_has_budget_stage target components=false ->
  source_mixed_pipeline_bound_check target components values entries evidence=false.
Proof. intros;unfold source_mixed_pipeline_bound_check;rewrite H;reflexivity. Qed.

(** The host-side check of the flagged premises (design G2) of a caller of a session, with the session's own load. *)
Definition source_api_flag_premises_check target values entries premises :=
  check_flag_premises (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values premises.
Theorem source_api_flag_premises_check_sound : forall target values entries premises,
  source_api_flag_premises_check target values entries premises=true ->
  flag_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values premises.
Proof. intros;apply check_flag_premises_sound;assumption. Qed.
