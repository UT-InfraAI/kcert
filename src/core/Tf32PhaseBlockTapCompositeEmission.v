(** * Native emission for the async-sync-proved block-tap TF32 phase-convolution composite
      (#1697, #1706 Wave 2 Slice 4)

    Wraps [print_contract_bounds_module_checked_with_tf32_blocktap_composite] for
    [contraction.tf32_phase_blocktap] stages in the input-range TF32 route. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding NormalizedDeclarations NormalizedStructured NormalizedTypes.
From Kcert.Spec.target Require Import Capabilities Baseline.
From Kcert.Spec.machine Require Import ByteMemory Memref EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Analyses.staged Require Import AsyncRingOneRole.
From Kcert.Analyses.staged Require Tf32PhaseBlockTapComposite.
From Kcert.Emit Require Import NormalizedPrinter Tf32RowConvCompositePrinter Tf32PhaseBlockTapCompositePrinter.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch SourcePass SourceApi
  SourceNumericalPolicy SourceNumericalContext NumericalExecutionHandle TrackedExecutionHistory.
From Kcert.Core Require Import TrackedExecutionFacade ExecutionNativeMetadata.
Import ListNotations.

Section BlockTapComposite.
Context {target : baseline_target} {session : source_session target}
  {policy : bound_source_numerical_policy target (session_original _ session) (session_selector _ session)
              (session_schema _ session) (session_admission _ session)}
  {relations : source_numerical_context_relations}
  (context : source_numerical_context target session policy relations).

Definition tracked_emit_native_bounds_tf32_blocktap_composite (handle : tracked_execution_handle context)
    include_noalias (premises : list value_premise) :=
  print_contract_bounds_module_checked_with_tf32_blocktap_composite premises
    (Some (source_api_native_origin target session))
    (match config_address_width (source_contract_memory target) GlobalDomain with Index32 => 32 | Index64 => 64 end%Z)
    (source_contract_index target) include_noalias (tracked_native_parameters context handle)
    (session_schema _ session) (tracked_execution_source context handle).

Theorem tracked_tbts_emit_legacy : forall handle include_noalias premises out,
  tracked_emit_native_bounds_tf32_blocktap_composite handle include_noalias premises = (TbtLegacy, out) ->
  out = None.
Proof.
  intros handle include_noalias premises out Labelled.
  exact (print_contract_bounds_module_checked_with_tf32_blocktap_composite_legacy _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem tracked_tbts_emit_proved : forall handle include_noalias premises out,
  tracked_emit_native_bounds_tf32_blocktap_composite handle include_noalias premises = (TbtAsyncSyncProved, out) ->
  exists function plan header body c text,
    trc_one_function (tracked_execution_source context handle) = Some function /\
    function_body function = NormalizedRegion header body /\
    tbt_cfg_of plan (normalized_block_arguments header) = Some c /\
    tbt_gateb c (Tf32PhaseBlockTapComposite.tbt_kernel c) = true /\
    out = print_normalized_module_scoped_packets_using_function (fun _ => Some text) (tracked_execution_source context handle) /\
    tbt_one_role c (Tf32PhaseBlockTapComposite.tbt_kernel c).
Proof.
  intros handle include_noalias premises out Labelled.
  exact (print_contract_bounds_module_checked_with_tf32_blocktap_composite_proved _ _ _ _ _ _ _ _ _ Labelled).
Qed.
End BlockTapComposite.

(** ** Source-API wrappers *)
Definition source_api_emit_native_bounds_tf32_blocktap_composite target session (handle : source_handle target session)
    include_noalias (premises : list value_premise) :=
  print_contract_bounds_module_checked_with_tf32_blocktap_composite premises
    (Some (source_api_native_origin target session))
    (match config_address_width (source_contract_memory target) GlobalDomain with Index32 => 32 | Index64 => 64 end%Z)
    (source_contract_index target) include_noalias
    (checked_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle)) (session_schema _ session)
    (stage_source _ _ _ _ _ handle).

Theorem tbts_emit_legacy : forall target session (handle : source_handle target session) include_noalias premises out,
  source_api_emit_native_bounds_tf32_blocktap_composite target session handle include_noalias premises = (TbtLegacy, out) ->
  out = None.
Proof.
  intros target session handle include_noalias premises out Labelled.
  exact (print_contract_bounds_module_checked_with_tf32_blocktap_composite_legacy _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem tbts_emit_proved : forall target session (handle : source_handle target session) include_noalias premises out,
  source_api_emit_native_bounds_tf32_blocktap_composite target session handle include_noalias premises = (TbtAsyncSyncProved, out) ->
  exists function plan header body c text,
    trc_one_function (stage_source _ _ _ _ _ handle) = Some function /\
    function_body function = NormalizedRegion header body /\
    tbt_cfg_of plan (normalized_block_arguments header) = Some c /\
    tbt_gateb c (Tf32PhaseBlockTapComposite.tbt_kernel c) = true /\
    out = print_normalized_module_scoped_packets_using_function (fun _ => Some text) (stage_source _ _ _ _ _ handle) /\
    tbt_one_role c (Tf32PhaseBlockTapComposite.tbt_kernel c).
Proof.
  intros target session handle include_noalias premises out Labelled.
  exact (print_contract_bounds_module_checked_with_tf32_blocktap_composite_proved _ _ _ _ _ _ _ _ _ Labelled).
Qed.
