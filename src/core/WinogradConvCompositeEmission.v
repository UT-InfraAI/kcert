(** * Native emission for the async-sync-proved fused FP32 Winograd F(2x2, 3x3) composite
      (#1697, #1706 Wave 2 Slice 5)

    Wraps [print_contract_bounds_module_checked_with_winograd_composite] for
    [contraction.ordered_fp32_conv] 3-integer Winograd stages. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding NormalizedDeclarations NormalizedStructured NormalizedTypes.
From Kcert.Spec.target Require Import Capabilities Baseline.
From Kcert.Spec.machine Require Import ByteMemory Memref EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.staged Require Import AsyncRingOneRole.
From Kcert.Analyses.staged Require WinogradConvComposite.
From Kcert.Emit Require Import NormalizedPrinter Tf32RowConvCompositePrinter WinogradConvCompositePrinter.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch SourcePass SourceApi
  SourceNumericalPolicy SourceNumericalContext NumericalExecutionHandle TrackedExecutionHistory.
From Kcert.Core Require Import TrackedExecutionFacade ExecutionNativeMetadata.
Import ListNotations.

Section WinogradConvComposite.
Context {target : baseline_target} {session : source_session target}
  {policy : bound_source_numerical_policy target (session_original _ session) (session_selector _ session)
              (session_schema _ session) (session_admission _ session)}
  {relations : source_numerical_context_relations}
  (context : source_numerical_context target session policy relations).

Definition tracked_emit_native_bounds_winograd_composite (handle : tracked_execution_handle context)
    include_noalias (integers : list Z) :=
  print_contract_bounds_module_checked_with_winograd_composite
    (Some (source_api_native_origin target session))
    (match config_address_width (source_contract_memory target) GlobalDomain with Index32 => 32 | Index64 => 64 end%Z)
    integers (source_contract_index target) include_noalias (tracked_native_parameters context handle)
    (session_schema _ session) (tracked_execution_source context handle).

Theorem tracked_wgcs_conv_emit_legacy : forall handle include_noalias integers out,
  tracked_emit_native_bounds_winograd_composite handle include_noalias integers = (WgConvLegacy, out) ->
  out = None.
Proof.
  intros handle include_noalias integers out Labelled.
  exact (print_contract_bounds_module_checked_with_winograd_composite_legacy _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem tracked_wgcs_conv_emit_proved : forall handle include_noalias integers out,
  tracked_emit_native_bounds_winograd_composite handle include_noalias integers = (WgConvAsyncSyncProved, out) ->
  exists function plan header body c text,
    trc_one_function (tracked_execution_source context handle) = Some function /\
    function_body function = NormalizedRegion header body /\
    wgc_cfg_of plan (normalized_block_arguments header) = Some c /\
    wgc_gateb c (WinogradConvComposite.wgc_kernel c) = true /\
    out = print_normalized_module_scoped_packets_using_function (fun _ => Some text) (tracked_execution_source context handle) /\
    wgc_one_role (WinogradConvComposite.wgc_kernel c).
Proof.
  intros handle include_noalias integers out Labelled.
  exact (print_contract_bounds_module_checked_with_winograd_composite_proved _ _ _ _ _ _ _ _ _ Labelled).
Qed.
End WinogradConvComposite.

(** ** Source-API wrappers *)
Definition source_api_emit_native_bounds_winograd_composite target session (handle : source_handle target session)
    include_noalias (integers : list Z) :=
  print_contract_bounds_module_checked_with_winograd_composite
    (Some (source_api_native_origin target session))
    (match config_address_width (source_contract_memory target) GlobalDomain with Index32 => 32 | Index64 => 64 end%Z)
    integers (source_contract_index target) include_noalias
    (checked_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle)) (session_schema _ session)
    (stage_source _ _ _ _ _ handle).

Theorem wgcs_conv_emit_legacy : forall target session (handle : source_handle target session) include_noalias integers out,
  source_api_emit_native_bounds_winograd_composite target session handle include_noalias integers = (WgConvLegacy, out) ->
  out = None.
Proof.
  intros target session handle include_noalias integers out Labelled.
  exact (print_contract_bounds_module_checked_with_winograd_composite_legacy _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem wgcs_conv_emit_proved : forall target session (handle : source_handle target session) include_noalias integers out,
  source_api_emit_native_bounds_winograd_composite target session handle include_noalias integers = (WgConvAsyncSyncProved, out) ->
  exists function plan header body c text,
    trc_one_function (stage_source _ _ _ _ _ handle) = Some function /\
    function_body function = NormalizedRegion header body /\
    wgc_cfg_of plan (normalized_block_arguments header) = Some c /\
    wgc_gateb c (WinogradConvComposite.wgc_kernel c) = true /\
    out = print_normalized_module_scoped_packets_using_function (fun _ => Some text) (stage_source _ _ _ _ _ handle) /\
    wgc_one_role (WinogradConvComposite.wgc_kernel c).
Proof.
  intros target session handle include_noalias integers out Labelled.
  exact (print_contract_bounds_module_checked_with_winograd_composite_proved _ _ _ _ _ _ _ _ _ Labelled).
Qed.
