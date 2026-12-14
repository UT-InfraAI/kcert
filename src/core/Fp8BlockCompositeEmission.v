(** * The blockwise-scaled FP8 E4M3 emission with the async-sync-proved [wgmma] composite (KCert #1706 Wave 3)

    Wraps emit/Fp8BlockCompositePrinter.v for both the exact ([source_api_emit_fp8_block_composite])
    and tracked numerical ([tracked_emit_fp8_block_composite]) sessions:
    - [FbAsyncSyncProved]: typed MLIR composite passing [fb_gateb] ([fp8_emit_proved],
      [tracked_fp8_emit_proved], backed by [Fp8BlockComposite.fb_gate_one_role]);
    - [FbLegacy]: byte-identical fallback to [fp8_block_print_module] ([fp8_emit_legacy],
      [tracked_fp8_emit_legacy]). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding NormalizedDeclarations NormalizedStructured NormalizedTypes.
From Kcert.Spec.target Require Import Baseline PtxEpochSched PtxEpochBridge.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Analyses.ordered_gemm Require Import BFloatDotRecipe Fp8BlockRecipe.
From Kcert.Analyses.staged Require Import AsyncWgmmaOneRole.
From Kcert.Analyses.staged Require Fp8BlockComposite.
From Kcert.Analyses.plans Require Import BFloatDotPlan.
From Kcert.Emit Require Import NormalizedPrinter Tf32MmaCompositePrinter Fp8BlockCompositePrinter.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch SourcePass SourceApi
  SourceNumericalPolicy SourceNumericalContext NumericalExecutionHandle TrackedExecutionHistory.
From Kcert.Core Require Import TrackedExecutionFacade ExecutionNativeMetadata.
Import ListNotations.

Section Fp8BlockCompositeEmission.
Context {target : baseline_target} {session : source_session target}
  {policy : bound_source_numerical_policy target (session_original _ session) (session_selector _ session) (session_schema _ session) (session_admission _ session)}
  {relations : source_numerical_context_relations}
  (context : source_numerical_context target session policy relations).

Definition tracked_fp8_block_flags (handle : tracked_execution_handle context) (include_noalias : bool) : list bool :=
  let flags := tracked_native_noalias_mask context handle in
  if include_noalias then flags else map (fun _ => false) flags.

Definition tracked_emit_fp8_block_composite (handle : tracked_execution_handle context) (include_noalias : bool)
  : fb_label * option string :=
  fb_print_module_labelled target (source_api_native_origin target session)
    (tracked_fp8_block_flags handle include_noalias) (tracked_execution_source context handle).

Theorem tracked_fp8_emit_legacy : forall handle include_noalias out,
  tracked_emit_fp8_block_composite handle include_noalias = (FbLegacy, out) ->
  out = None.
Proof.
  intros handle include_noalias out Labelled.
  exact (fb_print_module_labelled_legacy _ _ _ _ _ Labelled).
Qed.

Theorem tracked_fp8_emit_proved : forall handle include_noalias out,
  tracked_emit_fp8_block_composite handle include_noalias = (FbAsyncSyncProved, out) ->
  exists rows blocks function header body c text,
    fp8_block_target target = Some rows /\
    fp8_block_shape rows (source_api_native_origin target session) = Some blocks /\
    tmc_one_function (tracked_execution_source context handle) = Some function /\
    bfloat_dot_origin_matchesb (source_api_native_origin target session) function = true /\
    function_body function = NormalizedRegion header body /\
    fb_cfg_of blocks (normalized_block_arguments header) = Some c /\
    fb_gateb c (Fp8BlockComposite.fb_kernel c) = true /\
    out = print_normalized_module_checked_using_function (fun _ => Some text) (tracked_execution_source context handle) /\
    (forall bo tc,
      bridge_safe (wst0 3) (solo (Fp8BlockComposite.fb_trace bo tc (Fp8BlockComposite.fb_kernel c))) /\
      thread_settled (Fp8BlockComposite.fb_trace bo tc (Fp8BlockComposite.fb_kernel c))).
Proof.
  intros handle include_noalias out Labelled.
  exact (fb_print_module_labelled_proved _ _ _ _ _ Labelled).
Qed.
End Fp8BlockCompositeEmission.

Definition source_api_fp8_block_flags target session (handle : source_handle target session) (include_noalias : bool) : list bool :=
  let flags := source_api_native_noalias_mask target session handle in
  if include_noalias then flags else map (fun _ => false) flags.

Definition source_api_emit_fp8_block_composite target session (handle : source_handle target session) (include_noalias : bool)
  : fb_label * option string :=
  fb_print_module_labelled target (source_api_native_origin target session)
    (source_api_fp8_block_flags target session handle include_noalias) (stage_source _ _ _ _ _ handle).

Theorem fp8_emit_legacy : forall target session (handle : source_handle target session) include_noalias out,
  source_api_emit_fp8_block_composite target session handle include_noalias = (FbLegacy, out) ->
  out = None.
Proof.
  intros target session handle include_noalias out Labelled.
  exact (fb_print_module_labelled_legacy _ _ _ _ _ Labelled).
Qed.

Theorem fp8_emit_proved : forall target session (handle : source_handle target session) include_noalias out,
  source_api_emit_fp8_block_composite target session handle include_noalias = (FbAsyncSyncProved, out) ->
  exists rows blocks function header body c text,
    fp8_block_target target = Some rows /\
    fp8_block_shape rows (source_api_native_origin target session) = Some blocks /\
    tmc_one_function (stage_source _ _ _ _ _ handle) = Some function /\
    bfloat_dot_origin_matchesb (source_api_native_origin target session) function = true /\
    function_body function = NormalizedRegion header body /\
    fb_cfg_of blocks (normalized_block_arguments header) = Some c /\
    fb_gateb c (Fp8BlockComposite.fb_kernel c) = true /\
    out = print_normalized_module_checked_using_function (fun _ => Some text) (stage_source _ _ _ _ _ handle) /\
    (forall bo tc,
      bridge_safe (wst0 3) (solo (Fp8BlockComposite.fb_trace bo tc (Fp8BlockComposite.fb_kernel c))) /\
      thread_settled (Fp8BlockComposite.fb_trace bo tc (Fp8BlockComposite.fb_kernel c))).
Proof.
  intros target session handle include_noalias out Labelled.
  exact (fb_print_module_labelled_proved _ _ _ _ _ Labelled).
Qed.
