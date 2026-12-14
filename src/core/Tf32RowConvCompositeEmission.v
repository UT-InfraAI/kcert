(** * Native emission for the async-sync-proved row-run TF32 convolution composite (#1697, #1706 Wave 2 Slice 1)

    Wraps [print_contract_bounds_module_checked_with_tf32_row_composite] (for plain and packed
    [Tf32RowConv] stages reached in the TF32 input-range route) and
    [print_contract_bounds_module_checked_with_tf32_row_epilogue_composite] (for
    [contraction.tf32_row_conv_epilogue] stages with allowlisted scalar epilogue ops) with
    source-API and tracked-execution soundness theorems. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding NormalizedDeclarations NormalizedStructured NormalizedTypes.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory Memref EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Analyses.staged Require Import AsyncRingOneRole AsyncVxKernel.
From Kcert.Analyses.staged Require Tf32RowConvComposite.
From Kcert.Analyses.plans Require Import Tf32RowConvPlan.
From Kcert.Emit Require Import NormalizedPrinter Tf32RowConvCompositePrinter.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch SourcePass SourceApi SourceNumericalPolicy SourceNumericalContext NumericalExecutionHandle TrackedExecutionHistory.
From Kcert.Core Require Import TrackedExecutionFacade ExecutionNativeMetadata.
Import ListNotations.

Section RowComposite.
Context {target : baseline_target} {session : source_session target}
  {policy : bound_source_numerical_policy target (session_original _ session) (session_selector _ session)
              (session_schema _ session) (session_admission _ session)}
  {relations : source_numerical_context_relations}
  (context : source_numerical_context target session policy relations).

Definition tracked_emit_native_bounds_tf32_row_composite (handle : tracked_execution_handle context)
    include_noalias (premises : list value_premise) :=
  print_contract_bounds_module_checked_with_tf32_row_composite premises (Some (source_api_native_origin target session))
    (match config_address_width (source_contract_memory target) GlobalDomain with Index32 => 32 | Index64 => 64 end%Z)
    (source_contract_index target) include_noalias (tracked_native_parameters context handle)
    (session_schema _ session) (tracked_execution_source context handle).

Theorem tracked_trcs_emit_legacy : forall handle include_noalias premises out,
  tracked_emit_native_bounds_tf32_row_composite handle include_noalias premises = (TrcLegacy, out) ->
  out = None.
Proof.
  intros handle include_noalias premises out Labelled.
  exact (print_contract_bounds_module_checked_with_tf32_row_composite_legacy _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem tracked_trcs_emit_proved : forall handle include_noalias premises out,
  tracked_emit_native_bounds_tf32_row_composite handle include_noalias premises = (TrcAsyncSyncProved, out) ->
  exists function plan header body c text,
    trc_one_function (tracked_execution_source context handle) = Some function /\
    function_body function = NormalizedRegion header body /\
    trc_cfg_of plan (tr_packed_requestedb function) (normalized_block_arguments header) = Some c /\
    trc_gateb c (Tf32RowConvComposite.trc_kernel c) = true /\
    out = print_normalized_module_scoped_packets_using_function (fun _ => Some text) (tracked_execution_source context handle) /\
    trc_one_role (Tf32RowConvComposite.trc_kernel c).
Proof.
  intros handle include_noalias premises out Labelled.
  exact (print_contract_bounds_module_checked_with_tf32_row_composite_proved _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Definition tracked_emit_native_bounds_tf32_row_epilogue_composite (handle : tracked_execution_handle context)
    include_noalias (premises : list value_premise) :=
  print_contract_bounds_module_checked_with_tf32_row_epilogue_composite premises (Some (source_api_native_origin target session))
    (match config_address_width (source_contract_memory target) GlobalDomain with Index32 => 32 | Index64 => 64 end%Z)
    (source_contract_index target) include_noalias (tracked_native_parameters context handle)
    (session_schema _ session) (tracked_execution_source context handle).

Theorem tracked_trecs_emit_legacy : forall handle include_noalias premises out,
  tracked_emit_native_bounds_tf32_row_epilogue_composite handle include_noalias premises = (TrcLegacy, out) ->
  out = None.
Proof.
  intros handle include_noalias premises out Labelled.
  exact (print_contract_bounds_module_checked_with_tf32_row_epilogue_composite_legacy _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem tracked_trecs_emit_proved : forall handle include_noalias premises out,
  tracked_emit_native_bounds_tf32_row_epilogue_composite handle include_noalias premises = (TrcAsyncSyncProved, out) ->
  exists function plan header body c text,
    trc_one_function (tracked_execution_source context handle) = Some function /\
    function_body function = NormalizedRegion header body /\
    trce_cfg_of plan (normalized_block_arguments header) = Some c /\
    trc_gateb c (Tf32RowConvComposite.trc_kernel c) = true /\
    out = print_normalized_module_scoped_packets_using_function (fun _ => Some text) (tracked_execution_source context handle) /\
    trc_one_role (Tf32RowConvComposite.trc_kernel c).
Proof.
  intros handle include_noalias premises out Labelled.
  exact (print_contract_bounds_module_checked_with_tf32_row_epilogue_composite_proved _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Definition tracked_emit_native_bounds_tf32_row_interleave_composite (handle : tracked_execution_handle context)
    include_noalias (premises : list value_premise) (grid : Z) :=
  print_contract_bounds_module_checked_with_tf32_row_interleave_composite premises (Some (source_api_native_origin target session))
    (match config_address_width (source_contract_memory target) GlobalDomain with Index32 => 32 | Index64 => 64 end%Z)
    (source_contract_index target) include_noalias (tracked_native_parameters context handle)
    (session_schema _ session) grid (tracked_execution_source context handle).

Theorem tracked_trics_emit_legacy : forall handle include_noalias premises grid out,
  tracked_emit_native_bounds_tf32_row_interleave_composite handle include_noalias premises grid = (TrcLegacy, out) ->
  out = None.
Proof.
  intros handle include_noalias premises grid out Labelled.
  exact (print_contract_bounds_module_checked_with_tf32_row_interleave_composite_legacy _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem tracked_trics_emit_proved : forall handle include_noalias premises grid out,
  tracked_emit_native_bounds_tf32_row_interleave_composite handle include_noalias premises grid = (TrcAsyncSyncProved, out) ->
  exists function plan header body c text,
    trc_one_function (tracked_execution_source context handle) = Some function /\
    function_body function = NormalizedRegion header body /\
    trci_cfg_of plan (normalized_block_arguments header) = Some c /\
    trc_gateb c (Tf32RowConvComposite.trc_kernel c) = true /\
    out = print_normalized_module_scoped_packets_using_function (fun _ => Some text) (tracked_execution_source context handle) /\
    trc_one_role (Tf32RowConvComposite.trc_kernel c).
Proof.
  intros handle include_noalias premises grid out Labelled.
  exact (print_contract_bounds_module_checked_with_tf32_row_interleave_composite_proved _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.
End RowComposite.

Definition source_api_emit_native_bounds_tf32_row_composite target session (handle : source_handle target session)
    include_noalias (premises : list value_premise) :=
  print_contract_bounds_module_checked_with_tf32_row_composite premises (Some (source_api_native_origin target session))
    (match config_address_width (source_contract_memory target) GlobalDomain with Index32 => 32 | Index64 => 64 end%Z)
    (source_contract_index target) include_noalias
    (checked_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle)) (session_schema _ session)
    (stage_source _ _ _ _ _ handle).

Theorem trcs_emit_legacy : forall target session (handle : source_handle target session) include_noalias premises out,
  source_api_emit_native_bounds_tf32_row_composite target session handle include_noalias premises = (TrcLegacy, out) ->
  out = None.
Proof.
  intros target session handle include_noalias premises out Labelled.
  exact (print_contract_bounds_module_checked_with_tf32_row_composite_legacy _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem trcs_emit_proved : forall target session (handle : source_handle target session) include_noalias premises out,
  source_api_emit_native_bounds_tf32_row_composite target session handle include_noalias premises = (TrcAsyncSyncProved, out) ->
  exists function plan header body c text,
    trc_one_function (stage_source _ _ _ _ _ handle) = Some function /\
    function_body function = NormalizedRegion header body /\
    trc_cfg_of plan (tr_packed_requestedb function) (normalized_block_arguments header) = Some c /\
    trc_gateb c (Tf32RowConvComposite.trc_kernel c) = true /\
    out = print_normalized_module_scoped_packets_using_function (fun _ => Some text) (stage_source _ _ _ _ _ handle) /\
    trc_one_role (Tf32RowConvComposite.trc_kernel c).
Proof.
  intros target session handle include_noalias premises out Labelled.
  exact (print_contract_bounds_module_checked_with_tf32_row_composite_proved _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Definition source_api_emit_native_bounds_tf32_row_epilogue_composite target session (handle : source_handle target session)
    include_noalias (premises : list value_premise) :=
  print_contract_bounds_module_checked_with_tf32_row_epilogue_composite premises (Some (source_api_native_origin target session))
    (match config_address_width (source_contract_memory target) GlobalDomain with Index32 => 32 | Index64 => 64 end%Z)
    (source_contract_index target) include_noalias
    (checked_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle)) (session_schema _ session)
    (stage_source _ _ _ _ _ handle).

Theorem trecs_emit_legacy : forall target session (handle : source_handle target session) include_noalias premises out,
  source_api_emit_native_bounds_tf32_row_epilogue_composite target session handle include_noalias premises = (TrcLegacy, out) ->
  out = None.
Proof.
  intros target session handle include_noalias premises out Labelled.
  exact (print_contract_bounds_module_checked_with_tf32_row_epilogue_composite_legacy _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem trecs_emit_proved : forall target session (handle : source_handle target session) include_noalias premises out,
  source_api_emit_native_bounds_tf32_row_epilogue_composite target session handle include_noalias premises = (TrcAsyncSyncProved, out) ->
  exists function plan header body c text,
    trc_one_function (stage_source _ _ _ _ _ handle) = Some function /\
    function_body function = NormalizedRegion header body /\
    trce_cfg_of plan (normalized_block_arguments header) = Some c /\
    trc_gateb c (Tf32RowConvComposite.trc_kernel c) = true /\
    out = print_normalized_module_scoped_packets_using_function (fun _ => Some text) (stage_source _ _ _ _ _ handle) /\
    trc_one_role (Tf32RowConvComposite.trc_kernel c).
Proof.
  intros target session handle include_noalias premises out Labelled.
  exact (print_contract_bounds_module_checked_with_tf32_row_epilogue_composite_proved _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Definition source_api_emit_native_bounds_tf32_row_interleave_composite target session (handle : source_handle target session)
    include_noalias (premises : list value_premise) (grid : Z) :=
  print_contract_bounds_module_checked_with_tf32_row_interleave_composite premises (Some (source_api_native_origin target session))
    (match config_address_width (source_contract_memory target) GlobalDomain with Index32 => 32 | Index64 => 64 end%Z)
    (source_contract_index target) include_noalias
    (checked_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle)) (session_schema _ session)
    grid (stage_source _ _ _ _ _ handle).

Theorem trics_emit_legacy : forall target session (handle : source_handle target session) include_noalias premises grid out,
  source_api_emit_native_bounds_tf32_row_interleave_composite target session handle include_noalias premises grid = (TrcLegacy, out) ->
  out = None.
Proof.
  intros target session handle include_noalias premises grid out Labelled.
  exact (print_contract_bounds_module_checked_with_tf32_row_interleave_composite_legacy _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem trics_emit_proved : forall target session (handle : source_handle target session) include_noalias premises grid out,
  source_api_emit_native_bounds_tf32_row_interleave_composite target session handle include_noalias premises grid = (TrcAsyncSyncProved, out) ->
  exists function plan header body c text,
    trc_one_function (stage_source _ _ _ _ _ handle) = Some function /\
    function_body function = NormalizedRegion header body /\
    trci_cfg_of plan (normalized_block_arguments header) = Some c /\
    trc_gateb c (Tf32RowConvComposite.trc_kernel c) = true /\
    out = print_normalized_module_scoped_packets_using_function (fun _ => Some text) (stage_source _ _ _ _ _ handle) /\
    trc_one_role (Tf32RowConvComposite.trc_kernel c).
Proof.
  intros target session handle include_noalias premises grid out Labelled.
  exact (print_contract_bounds_module_checked_with_tf32_row_interleave_composite_proved _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.
