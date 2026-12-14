(** * Native emission for the async-sync-proved generalized TF32 convolution & Conv1d
      composites (#1697, #1706 Wave 2 Slice 2)

    Wraps:
    1. [print_contract_bounds_module_checked_with_tf32_conv_input_range] (TF32 input-range
       route: [t3_native_plan_of] split_tf32_conv, [tc_native_plan_of] Conv1d,
       [tg_premised_plan_of] guard-free / narrow, [tg_native_plan_of] guarded, and
       [tp_native_plan_of] flag-gated prerounded / periodic),
    2. [print_contract_bounds_module_checked_with_tf32_conv_composite] (non-premised TF32
       route: Conv1d, guarded [Tf32Conv], and flag-gated prerounded / periodic),
    3. [print_contract_bounds_module_checked_with_tf32_direct_epilogue_composite]
       (direct-class [contraction.tf32_row_conv_epilogue] stages). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding NormalizedDeclarations NormalizedStructured NormalizedTypes.
From Kcert.Spec.target Require Import Capabilities Baseline.
From Kcert.Spec.machine Require Import ByteMemory Memref EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Analyses.staged Require Import AsyncRingOneRole AsyncRingTrail AsyncVxKernel AsyncTrailKernel.
From Kcert.Analyses.staged Require Tf32ConvComposite.
From Kcert.Emit Require Import NormalizedPrinter Tf32RowConvCompositePrinter Tf32ConvCompositePrinter.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch SourcePass SourceApi
  SourceNumericalPolicy SourceNumericalContext NumericalExecutionHandle TrackedExecutionHistory.
From Kcert.Core Require Import TrackedExecutionFacade ExecutionNativeMetadata SplitTf32SourcePlan
  Tf32NativeEmission.
Import ListNotations.

Section ConvComposite.
Context {target : baseline_target} {session : source_session target}
  {policy : bound_source_numerical_policy target (session_original _ session) (session_selector _ session)
              (session_schema _ session) (session_admission _ session)}
  {relations : source_numerical_context_relations}
  (context : source_numerical_context target session policy relations).

(** Route 1: Input-range TF32 route (with value premises). *)
Definition tracked_emit_native_bounds_tf32_conv_input_range (handle : tracked_execution_handle context)
    include_noalias (premises : list value_premise) :=
  print_contract_bounds_module_checked_with_tf32_conv_input_range (t3_targetb target) premises
    (Some (source_api_native_origin target session))
    (match config_address_width (source_contract_memory target) GlobalDomain with Index32 => 32 | Index64 => 64 end%Z)
    (source_contract_index target) include_noalias (tracked_native_parameters context handle)
    (session_schema _ session) (tracked_execution_source context handle).

Theorem tracked_tgcs_ir_emit_legacy : forall handle include_noalias premises out,
  tracked_emit_native_bounds_tf32_conv_input_range handle include_noalias premises = (TgcLegacy, out) ->
  out = None.
Proof.
  intros handle include_noalias premises out Labelled.
  exact (print_contract_bounds_module_checked_with_tf32_conv_input_range_legacy _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem tracked_tgcs_ir_emit_proved : forall handle include_noalias premises out,
  tracked_emit_native_bounds_tf32_conv_input_range handle include_noalias premises = (TgcAsyncSyncProved, out) ->
  exists function rp header body c text,
    trc_one_function (tracked_execution_source context handle) = Some function /\
    function_body function = NormalizedRegion header body /\
    tgc_reached_cfg rp (normalized_block_arguments header) = Some (inl c) /\
    tgc_gateb c (Tf32ConvComposite.tgc_kernel c) = true /\
    out = print_normalized_module_scoped_packets_using_function (fun _ => Some text) (tracked_execution_source context handle) /\
    tgc_one_role c (Tf32ConvComposite.tgc_kernel c).
Proof.
  intros handle include_noalias premises out Labelled.
  exact (print_contract_bounds_module_checked_with_tf32_conv_input_range_proved _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem tracked_tgcs_ir_emit_conv1d : forall handle include_noalias premises out,
  tracked_emit_native_bounds_tf32_conv_input_range handle include_noalias premises = (TgcConv1dProved, out) ->
  exists function rp header body c text,
    trc_one_function (tracked_execution_source context handle) = Some function /\
    function_body function = NormalizedRegion header body /\
    tgc_reached_cfg rp (normalized_block_arguments header) = Some (inr c) /\
    tcc1d_gateb c (Tf32ConvComposite.tcc1d_kernel c) = true /\
    out = print_normalized_module_scoped_packets_using_function (fun _ => Some text) (tracked_execution_source context handle) /\
    tcc1d_one_role c (Tf32ConvComposite.tcc1d_kernel c).
Proof.
  intros handle include_noalias premises out Labelled.
  exact (print_contract_bounds_module_checked_with_tf32_conv_input_range_conv1d _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.

(** Route 2: Non-premised TF32 route (no value premises). *)
Definition tracked_emit_native_bounds_tf32_conv_composite (handle : tracked_execution_handle context)
    include_noalias :=
  if t3_module_requestedb (tracked_execution_source context handle) then (TgcLegacy, None) else
  print_contract_bounds_module_checked_with_tf32_conv_composite
    (target_capableb capability_wgmma target) (source_tf32_wgmma_tma_targetb target)
    (Some (source_api_native_origin target session))
    (match config_address_width (source_contract_memory target) GlobalDomain with Index32 => 32 | Index64 => 64 end%Z)
    (source_contract_index target) include_noalias (tracked_native_parameters context handle)
    (session_schema _ session) (tracked_execution_source context handle).

Theorem tracked_tgcs_emit_legacy : forall handle include_noalias out,
  tracked_emit_native_bounds_tf32_conv_composite handle include_noalias = (TgcLegacy, out) ->
  out = None.
Proof.
  intros handle include_noalias out Labelled.
  unfold tracked_emit_native_bounds_tf32_conv_composite in Labelled.
  destruct (t3_module_requestedb _); [injection Labelled as <-; reflexivity |].
  exact (print_contract_bounds_module_checked_with_tf32_conv_composite_legacy _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem tracked_tgcs_emit_proved : forall handle include_noalias out,
  tracked_emit_native_bounds_tf32_conv_composite handle include_noalias = (TgcAsyncSyncProved, out) ->
  exists function rp header body c text,
    trc_one_function (tracked_execution_source context handle) = Some function /\
    function_body function = NormalizedRegion header body /\
    tgc_reached_cfg rp (normalized_block_arguments header) = Some (inl c) /\
    tgc_gateb c (Tf32ConvComposite.tgc_kernel c) = true /\
    out = print_normalized_module_scoped_packets_using_function (fun _ => Some text) (tracked_execution_source context handle) /\
    tgc_one_role c (Tf32ConvComposite.tgc_kernel c).
Proof.
  intros handle include_noalias out Labelled.
  unfold tracked_emit_native_bounds_tf32_conv_composite in Labelled.
  destruct (t3_module_requestedb _); [discriminate |].
  exact (print_contract_bounds_module_checked_with_tf32_conv_composite_proved _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem tracked_tgcs_emit_conv1d : forall handle include_noalias out,
  tracked_emit_native_bounds_tf32_conv_composite handle include_noalias = (TgcConv1dProved, out) ->
  exists function rp header body c text,
    trc_one_function (tracked_execution_source context handle) = Some function /\
    function_body function = NormalizedRegion header body /\
    tgc_reached_cfg rp (normalized_block_arguments header) = Some (inr c) /\
    tcc1d_gateb c (Tf32ConvComposite.tcc1d_kernel c) = true /\
    out = print_normalized_module_scoped_packets_using_function (fun _ => Some text) (tracked_execution_source context handle) /\
    tcc1d_one_role c (Tf32ConvComposite.tcc1d_kernel c).
Proof.
  intros handle include_noalias out Labelled.
  unfold tracked_emit_native_bounds_tf32_conv_composite in Labelled.
  destruct (t3_module_requestedb _); [discriminate |].
  exact (print_contract_bounds_module_checked_with_tf32_conv_composite_conv1d _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.

(** Route 3: Direct-class [contraction.tf32_row_conv_epilogue]. *)
Definition tracked_emit_native_bounds_tf32_direct_epilogue_composite (handle : tracked_execution_handle context)
    include_noalias (premises : list value_premise) :=
  print_contract_bounds_module_checked_with_tf32_direct_epilogue_composite premises
    (Some (source_api_native_origin target session))
    (match config_address_width (source_contract_memory target) GlobalDomain with Index32 => 32 | Index64 => 64 end%Z)
    (source_contract_index target) include_noalias (tracked_native_parameters context handle)
    (session_schema _ session) (tracked_execution_source context handle).

Theorem tracked_tgces_emit_legacy : forall handle include_noalias premises out,
  tracked_emit_native_bounds_tf32_direct_epilogue_composite handle include_noalias premises = (TgcLegacy, out) ->
  out = None.
Proof.
  intros handle include_noalias premises out Labelled.
  exact (print_contract_bounds_module_checked_with_tf32_direct_epilogue_composite_legacy _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem tracked_tgces_emit_proved : forall handle include_noalias premises out,
  tracked_emit_native_bounds_tf32_direct_epilogue_composite handle include_noalias premises = (TgcAsyncSyncProved, out) ->
  exists function plan header body c text,
    trc_one_function (tracked_execution_source context handle) = Some function /\
    function_body function = NormalizedRegion header body /\
    tgc_cfg_of_epilogue plan (normalized_block_arguments header) = Some c /\
    tgc_gateb c (Tf32ConvComposite.tgc_kernel c) = true /\
    out = print_normalized_module_scoped_packets_using_function (fun _ => Some text) (tracked_execution_source context handle) /\
    tgc_one_role c (Tf32ConvComposite.tgc_kernel c).
Proof.
  intros handle include_noalias premises out Labelled.
  exact (print_contract_bounds_module_checked_with_tf32_direct_epilogue_composite_proved _ _ _ _ _ _ _ _ _ Labelled).
Qed.
End ConvComposite.

(** ** Source-API wrappers *)
Definition source_api_emit_native_bounds_tf32_conv_input_range target session (handle : source_handle target session)
    include_noalias (premises : list value_premise) :=
  print_contract_bounds_module_checked_with_tf32_conv_input_range (t3_targetb target) premises
    (Some (source_api_native_origin target session))
    (match config_address_width (source_contract_memory target) GlobalDomain with Index32 => 32 | Index64 => 64 end%Z)
    (source_contract_index target) include_noalias
    (checked_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle)) (session_schema _ session)
    (stage_source _ _ _ _ _ handle).

Theorem tgcs_ir_emit_legacy : forall target session (handle : source_handle target session) include_noalias premises out,
  source_api_emit_native_bounds_tf32_conv_input_range target session handle include_noalias premises = (TgcLegacy, out) ->
  out = None.
Proof.
  intros target session handle include_noalias premises out Labelled.
  exact (print_contract_bounds_module_checked_with_tf32_conv_input_range_legacy _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem tgcs_ir_emit_proved : forall target session (handle : source_handle target session) include_noalias premises out,
  source_api_emit_native_bounds_tf32_conv_input_range target session handle include_noalias premises = (TgcAsyncSyncProved, out) ->
  exists function rp header body c text,
    trc_one_function (stage_source _ _ _ _ _ handle) = Some function /\
    function_body function = NormalizedRegion header body /\
    tgc_reached_cfg rp (normalized_block_arguments header) = Some (inl c) /\
    tgc_gateb c (Tf32ConvComposite.tgc_kernel c) = true /\
    out = print_normalized_module_scoped_packets_using_function (fun _ => Some text) (stage_source _ _ _ _ _ handle) /\
    tgc_one_role c (Tf32ConvComposite.tgc_kernel c).
Proof.
  intros target session handle include_noalias premises out Labelled.
  exact (print_contract_bounds_module_checked_with_tf32_conv_input_range_proved _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem tgcs_ir_emit_conv1d : forall target session (handle : source_handle target session) include_noalias premises out,
  source_api_emit_native_bounds_tf32_conv_input_range target session handle include_noalias premises = (TgcConv1dProved, out) ->
  exists function rp header body c text,
    trc_one_function (stage_source _ _ _ _ _ handle) = Some function /\
    function_body function = NormalizedRegion header body /\
    tgc_reached_cfg rp (normalized_block_arguments header) = Some (inr c) /\
    tcc1d_gateb c (Tf32ConvComposite.tcc1d_kernel c) = true /\
    out = print_normalized_module_scoped_packets_using_function (fun _ => Some text) (stage_source _ _ _ _ _ handle) /\
    tcc1d_one_role c (Tf32ConvComposite.tcc1d_kernel c).
Proof.
  intros target session handle include_noalias premises out Labelled.
  exact (print_contract_bounds_module_checked_with_tf32_conv_input_range_conv1d _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Definition source_api_emit_native_bounds_tf32_conv_composite target session (handle : source_handle target session)
    include_noalias :=
  if t3_module_requestedb (stage_source _ _ _ _ _ handle) then (TgcLegacy, None) else
  print_contract_bounds_module_checked_with_tf32_conv_composite
    (target_capableb capability_wgmma target) (source_tf32_wgmma_tma_targetb target)
    (Some (source_api_native_origin target session))
    (match config_address_width (source_contract_memory target) GlobalDomain with Index32 => 32 | Index64 => 64 end%Z)
    (source_contract_index target) include_noalias
    (checked_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle)) (session_schema _ session)
    (stage_source _ _ _ _ _ handle).

Theorem tgcs_emit_legacy : forall target session (handle : source_handle target session) include_noalias out,
  source_api_emit_native_bounds_tf32_conv_composite target session handle include_noalias = (TgcLegacy, out) ->
  out = None.
Proof.
  intros target session handle include_noalias out Labelled.
  unfold source_api_emit_native_bounds_tf32_conv_composite in Labelled.
  destruct (t3_module_requestedb _); [injection Labelled as <-; reflexivity |].
  exact (print_contract_bounds_module_checked_with_tf32_conv_composite_legacy _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem tgcs_emit_proved : forall target session (handle : source_handle target session) include_noalias out,
  source_api_emit_native_bounds_tf32_conv_composite target session handle include_noalias = (TgcAsyncSyncProved, out) ->
  exists function rp header body c text,
    trc_one_function (stage_source _ _ _ _ _ handle) = Some function /\
    function_body function = NormalizedRegion header body /\
    tgc_reached_cfg rp (normalized_block_arguments header) = Some (inl c) /\
    tgc_gateb c (Tf32ConvComposite.tgc_kernel c) = true /\
    out = print_normalized_module_scoped_packets_using_function (fun _ => Some text) (stage_source _ _ _ _ _ handle) /\
    tgc_one_role c (Tf32ConvComposite.tgc_kernel c).
Proof.
  intros target session handle include_noalias out Labelled.
  unfold source_api_emit_native_bounds_tf32_conv_composite in Labelled.
  destruct (t3_module_requestedb _); [discriminate |].
  exact (print_contract_bounds_module_checked_with_tf32_conv_composite_proved _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem tgcs_emit_conv1d : forall target session (handle : source_handle target session) include_noalias out,
  source_api_emit_native_bounds_tf32_conv_composite target session handle include_noalias = (TgcConv1dProved, out) ->
  exists function rp header body c text,
    trc_one_function (stage_source _ _ _ _ _ handle) = Some function /\
    function_body function = NormalizedRegion header body /\
    tgc_reached_cfg rp (normalized_block_arguments header) = Some (inr c) /\
    tcc1d_gateb c (Tf32ConvComposite.tcc1d_kernel c) = true /\
    out = print_normalized_module_scoped_packets_using_function (fun _ => Some text) (stage_source _ _ _ _ _ handle) /\
    tcc1d_one_role c (Tf32ConvComposite.tcc1d_kernel c).
Proof.
  intros target session handle include_noalias out Labelled.
  unfold source_api_emit_native_bounds_tf32_conv_composite in Labelled.
  destruct (t3_module_requestedb _); [discriminate |].
  exact (print_contract_bounds_module_checked_with_tf32_conv_composite_conv1d _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Definition source_api_emit_native_bounds_tf32_direct_epilogue_composite target session (handle : source_handle target session)
    include_noalias (premises : list value_premise) :=
  print_contract_bounds_module_checked_with_tf32_direct_epilogue_composite premises
    (Some (source_api_native_origin target session))
    (match config_address_width (source_contract_memory target) GlobalDomain with Index32 => 32 | Index64 => 64 end%Z)
    (source_contract_index target) include_noalias
    (checked_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle)) (session_schema _ session)
    (stage_source _ _ _ _ _ handle).

Theorem tgces_emit_legacy : forall target session (handle : source_handle target session) include_noalias premises out,
  source_api_emit_native_bounds_tf32_direct_epilogue_composite target session handle include_noalias premises = (TgcLegacy, out) ->
  out = None.
Proof.
  intros target session handle include_noalias premises out Labelled.
  exact (print_contract_bounds_module_checked_with_tf32_direct_epilogue_composite_legacy _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem tgces_emit_proved : forall target session (handle : source_handle target session) include_noalias premises out,
  source_api_emit_native_bounds_tf32_direct_epilogue_composite target session handle include_noalias premises = (TgcAsyncSyncProved, out) ->
  exists function plan header body c text,
    trc_one_function (stage_source _ _ _ _ _ handle) = Some function /\
    function_body function = NormalizedRegion header body /\
    tgc_cfg_of_epilogue plan (normalized_block_arguments header) = Some c /\
    tgc_gateb c (Tf32ConvComposite.tgc_kernel c) = true /\
    out = print_normalized_module_scoped_packets_using_function (fun _ => Some text) (stage_source _ _ _ _ _ handle) /\
    tgc_one_role c (Tf32ConvComposite.tgc_kernel c).
Proof.
  intros target session handle include_noalias premises out Labelled.
  exact (print_contract_bounds_module_checked_with_tf32_direct_epilogue_composite_proved _ _ _ _ _ _ _ _ _ Labelled).
Qed.
