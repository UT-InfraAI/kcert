(** * The TF32 input-range emission with the async-sync-proved GEMM composite (#1697)

    [tracked_emit_native_bounds_tf32_input_range] / [source_api_emit_native_bounds_tf32_input_range]
    (core/Tf32InputRangeEmission.v) with the composite of emit/Tf32MmaCompositePrinter.v in place of the
    guard-free single-pass GEMM text, and its label:
    - [TmcAsyncSyncProved]: the composite text ([tmc_module_labelled_proved]; its gate gives
      [tc_gate_one_role]);
    - [TmcSplitTrailProved]: the split-TF32 composite text in place of the split-TF32 GEMM text
      ([tmc_module_labelled_split]; its gate gives [sg_gate_one_role]);
    - [TmcLegacy]: exactly the text of the input-range emission ([tcs_emit_legacy],
      [tracked_tcs_emit_legacy]). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding NormalizedDeclarations NormalizedStructured NormalizedTypes.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory Memref.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.staged Require Import AsyncRingOneRole AsyncVxKernel.
From Kcert.Analyses.staged Require Tf32MmaComposite SplitTf32Composite.
From Kcert.Emit Require Import NormalizedPrinter Tf32Dispatch Tf32MmaCompositePrinter.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch SourcePass SourceApi SourceNumericalPolicy SourceNumericalContext NumericalExecutionHandle.
From Kcert.Framework Require Import TrackedExecutionHistory.
From Kcert.Core Require Import TrackedExecutionFacade ExecutionNativeMetadata SplitTf32SourcePlan Tf32InputRangeEmission.
Import ListNotations.

Section Tf32Composite.
Context {target:baseline_target}{session:source_session target}
 {policy:bound_source_numerical_policy target(session_original _ session)(session_selector _ session)(session_schema _ session)(session_admission _ session)}
 {relations:source_numerical_context_relations}(context:source_numerical_context target session policy relations).
Definition tracked_emit_native_bounds_tf32_composite (handle:tracked_execution_handle context) include_noalias (premises:list value_premise) :=
 print_contract_bounds_module_checked_with_tf32_composite (t3_targetb target) premises (Some (source_api_native_origin target session))
 (match config_address_width (source_contract_memory target) GlobalDomain with Index32=>32|Index64=>64 end%Z)
 (baseline_vector_transport (selected_contract target)) (baseline_floating (selected_contract target)) (source_contract_index target) include_noalias
 (tracked_native_parameters context handle) (session_schema _ session) (tracked_execution_source context handle).
Theorem tracked_tcs_emit_legacy : forall handle include_noalias premises out,
  tracked_emit_native_bounds_tf32_composite handle include_noalias premises=(TmcLegacy,out) ->
  out=tracked_emit_native_bounds_tf32_input_range context handle include_noalias premises.
Proof. intros handle include_noalias premises out Labelled. exact (print_contract_bounds_module_checked_with_tf32_composite_legacy _ _ _ _ _ _ _ _ _ _ _ _ Labelled). Qed.
Theorem tracked_tcs_emit_proved : forall handle include_noalias premises out,
  tracked_emit_native_bounds_tf32_composite handle include_noalias premises=(TmcAsyncSyncProved,out) ->
  exists function plan header body c text,
    tmc_one_function (tracked_execution_source context handle)=Some function /\ function_body function=NormalizedRegion header body /\
    tmc_cfgs plan (normalized_block_arguments header) c /\ tmc_gateb c (Tf32MmaComposite.tc_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) (tracked_execution_source context handle) /\
    (forall bo tc, bridge_safe (ring_st0g (S (2*(Tf32MmaComposite.tc_ns c))) (Tf32MmaLayout.tc_nt c)) (solo (vk_trace (Tf32MmaComposite.tc_ns c) (Tf32MmaLayout.tc_nt c) bo tc (Tf32MmaComposite.tc_kernel c))) /\
      thread_settled (vk_trace (Tf32MmaComposite.tc_ns c) (Tf32MmaLayout.tc_nt c) bo tc (Tf32MmaComposite.tc_kernel c))).
Proof. intros handle include_noalias premises out Labelled. exact (print_contract_bounds_module_checked_with_tf32_composite_proved _ _ _ _ _ _ _ _ _ _ _ _ Labelled). Qed.
Theorem tracked_tcs_emit_split_proved : forall handle include_noalias premises out,
  tracked_emit_native_bounds_tf32_composite handle include_noalias premises=(TmcSplitTrailProved,out) ->
  exists function plan header body c text,
    tmc_one_function (tracked_execution_source context handle)=Some function /\ function_body function=NormalizedRegion header body /\
    tmc_split_cfg_of plan (normalized_block_arguments header)=Some c /\ tmc_split_gateb c (SplitTf32Composite.sg_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) (tracked_execution_source context handle) /\
    tmc_split_one_role (SplitTf32Composite.sg_kernel c).
Proof. intros handle include_noalias premises out Labelled. exact (print_contract_bounds_module_checked_with_tf32_composite_split _ _ _ _ _ _ _ _ _ _ _ _ Labelled). Qed.
End Tf32Composite.

Definition source_api_emit_native_bounds_tf32_composite target session (handle:source_handle target session) include_noalias
  (premises:list value_premise) :=
  print_contract_bounds_module_checked_with_tf32_composite (t3_targetb target) premises (Some (source_api_native_origin target session))
    (match config_address_width (source_contract_memory target) GlobalDomain with Index32=>32 | Index64=>64 end%Z)
    (baseline_vector_transport (selected_contract target)) (baseline_floating (selected_contract target)) (source_contract_index target) include_noalias
    (checked_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle)) (session_schema _ session) (stage_source _ _ _ _ _ handle).
Theorem tcs_emit_legacy : forall target session (handle:source_handle target session) include_noalias premises out,
  source_api_emit_native_bounds_tf32_composite target session handle include_noalias premises=(TmcLegacy,out) ->
  out=source_api_emit_native_bounds_tf32_input_range target session handle include_noalias premises.
Proof. intros target session handle include_noalias premises out Labelled. exact (print_contract_bounds_module_checked_with_tf32_composite_legacy _ _ _ _ _ _ _ _ _ _ _ _ Labelled). Qed.
Theorem tcs_emit_proved : forall target session (handle:source_handle target session) include_noalias premises out,
  source_api_emit_native_bounds_tf32_composite target session handle include_noalias premises=(TmcAsyncSyncProved,out) ->
  exists function plan header body c text,
    tmc_one_function (stage_source _ _ _ _ _ handle)=Some function /\ function_body function=NormalizedRegion header body /\
    tmc_cfgs plan (normalized_block_arguments header) c /\ tmc_gateb c (Tf32MmaComposite.tc_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) (stage_source _ _ _ _ _ handle) /\
    (forall bo tc, bridge_safe (ring_st0g (S (2*(Tf32MmaComposite.tc_ns c))) (Tf32MmaLayout.tc_nt c)) (solo (vk_trace (Tf32MmaComposite.tc_ns c) (Tf32MmaLayout.tc_nt c) bo tc (Tf32MmaComposite.tc_kernel c))) /\
      thread_settled (vk_trace (Tf32MmaComposite.tc_ns c) (Tf32MmaLayout.tc_nt c) bo tc (Tf32MmaComposite.tc_kernel c))).
Proof. intros target session handle include_noalias premises out Labelled. exact (print_contract_bounds_module_checked_with_tf32_composite_proved _ _ _ _ _ _ _ _ _ _ _ _ Labelled). Qed.
Theorem tcs_emit_split_proved : forall target session (handle:source_handle target session) include_noalias premises out,
  source_api_emit_native_bounds_tf32_composite target session handle include_noalias premises=(TmcSplitTrailProved,out) ->
  exists function plan header body c text,
    tmc_one_function (stage_source _ _ _ _ _ handle)=Some function /\ function_body function=NormalizedRegion header body /\
    tmc_split_cfg_of plan (normalized_block_arguments header)=Some c /\ tmc_split_gateb c (SplitTf32Composite.sg_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) (stage_source _ _ _ _ _ handle) /\
    tmc_split_one_role (SplitTf32Composite.sg_kernel c).
Proof. intros target session handle include_noalias premises out Labelled. exact (print_contract_bounds_module_checked_with_tf32_composite_split _ _ _ _ _ _ _ _ _ _ _ _ Labelled). Qed.
