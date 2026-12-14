(** * The TF32 emission with the async-sync-proved [wgmma] GEMM composites (#1697, #1706 Wave 3)

    [tracked_emit_native_bounds_tf32] / [source_api_emit_native_bounds_tf32] (core/Tf32NativeEmission.v) with the
    composites of emit/WgmmaTf32CompositePrinter.v in place of the plain-load, TMA-staged, and split-TF32
    [wgmma] GEMM texts, and their labels:
    - [WgcAsyncSyncProved]: plain-load TF32 [wgmma] composite (NN and TN, [wc_gate_one_role]);
    - [WgcTmaAsyncSyncProved]: TMA-staged TF32 [wgmma] Option S composite (NN and TN, [wtc_gate_one_role]);
    - [WgcSplitWgmmaAsyncSyncProved]: split-TF32 [wgmma] composite (NN and TN, [wspc_gate_one_role]);
    - [WgcSplitTrailProved]: split-TF32 Ampere composite ([sg_gate_one_role]);
    - [WgcGuardedProved]: guarded single-pass Ampere composite ([tc_gate_one_role]);
    - [WgcLegacy]: exactly the text of the TF32 emission ([wgcs_emit_legacy], [tracked_wgcs_emit_legacy]). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding NormalizedDeclarations NormalizedStructured NormalizedTypes.
From Kcert.Spec.target Require Import Capabilities Baseline.
From Kcert.Spec.machine Require Import ByteMemory Memref EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxMbarPhases PtxEpochBridge PtxClusterSched PtxClusterWf PtxClusterPhases.
From Kcert.Analyses.staged Require Import AsyncWgmmaOneRole AsyncWgmmaKernel AsyncWgmmaTmaOneRole AsyncWgmmaTmaKernel
  AsyncWgmmaSplitKernel PhasedRingDef AsyncWgmmaPhasedKernel AsyncWgmmaPhasedExt
  ClusterLower ClusterPhaseSoundMc TwoRingDef AsyncWgmmaTwoRingKernel.
From Kcert.Analyses.staged Require WgmmaTf32Composite WgmmaTf32TmaComposite WgmmaTf32SplitComposite
  WgmmaConvComposite WgmmaConvGuardedComposite WgmmaPresplitComposite WgmmaWideComposite
  SplitTf32Composite Tf32MmaLayout Tf32MmaComposite.
From Kcert.Analyses.staged Require Import AsyncRingOneRole AsyncVxKernel.
From Kcert.Emit Require Import NormalizedPrinter WgmmaTf32GemmPrinter WgmmaPresplitEpiloguePrinter Tf32MmaCompositePrinter
 WgmmaConvCompositePrinter WgmmaPresplitCompositePrinter WgmmaWideCompositePrinter WgmmaTf32CompositePrinter.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch SourcePass SourceApi SourceNumericalPolicy SourceNumericalContext
 NumericalExecutionHandle.
From Kcert.Framework Require Import TrackedExecutionHistory.
From Kcert.Core Require Import TrackedExecutionFacade ExecutionNativeMetadata SplitTf32SourcePlan Tf32NativeEmission.
Import ListNotations.

Section WgmmaComposite.
Context {target:baseline_target}{session:source_session target}
 {policy:bound_source_numerical_policy target(session_original _ session)(session_selector _ session)(session_schema _ session)(session_admission _ session)}
 {relations:source_numerical_context_relations}(context:source_numerical_context target session policy relations).
Definition tracked_emit_native_bounds_tf32_wgmma_composite (handle:tracked_execution_handle context) include_noalias :=
 if t3_module_requestedb (tracked_execution_source context handle) then (WgcLegacy,None) else
 print_contract_bounds_module_checked_with_tf32_wgmma_composite (target_capableb capability_wgmma target) (source_tf32_wgmma_tma_targetb target)
 (Some (source_api_native_origin target session))
 (match config_address_width (source_contract_memory target) GlobalDomain with Index32=>32|Index64=>64 end%Z)
 (baseline_vector_transport (selected_contract target)) (baseline_floating (selected_contract target)) (source_contract_index target) include_noalias
 (tracked_native_parameters context handle) (session_schema _ session) (tracked_execution_source context handle).

Theorem tracked_wgcs_emit_legacy : forall handle include_noalias out,
  tracked_emit_native_bounds_tf32_wgmma_composite handle include_noalias=(WgcLegacy,out) ->
  out=tracked_emit_native_bounds_tf32 context handle include_noalias.
Proof.
  intros handle include_noalias out Labelled. unfold tracked_emit_native_bounds_tf32_wgmma_composite in Labelled.
  unfold tracked_emit_native_bounds_tf32.
  destruct (t3_module_requestedb _);[injection Labelled as <-;reflexivity|].
  exact (print_contract_bounds_module_checked_with_tf32_wgmma_composite_legacy _ _ _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem tracked_wgcs_emit_proved : forall handle include_noalias out,
  tracked_emit_native_bounds_tf32_wgmma_composite handle include_noalias=(WgcAsyncSyncProved,out) ->
  exists function plan header body c text,
    tmc_one_function (tracked_execution_source context handle)=Some function /\ wgp_tma plan=false /\ wgp_split plan=false /\
    function_body function=NormalizedRegion header body /\
    wgc_cfg_of plan (normalized_block_arguments header)=Some c /\ wgc_gateb c (WgmmaTf32Composite.wc_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) (tracked_execution_source context handle) /\
    (forall bo tc, bridge_safe (wst0 (wn WgmmaTf32Composite.wc_rs WgmmaTf32Composite.wc_ob WgmmaTf32Composite.wc_vb))
        (solo (wk_trace WgmmaTf32Composite.wc_rs WgmmaTf32Composite.wc_vb bo tc (WgmmaTf32Composite.wc_kernel c))) /\
      thread_settled (wk_trace WgmmaTf32Composite.wc_rs WgmmaTf32Composite.wc_vb bo tc (WgmmaTf32Composite.wc_kernel c))).
Proof.
  intros handle include_noalias out Labelled. unfold tracked_emit_native_bounds_tf32_wgmma_composite in Labelled.
  destruct (t3_module_requestedb _);[discriminate|].
  exact (print_contract_bounds_module_checked_with_tf32_wgmma_composite_proved _ _ _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem tracked_wgcs_emit_tma_proved : forall handle include_noalias out,
  tracked_emit_native_bounds_tf32_wgmma_composite handle include_noalias=(WgcTmaAsyncSyncProved,out) ->
  exists function plan header body c text,
    tmc_one_function (tracked_execution_source context handle)=Some function /\ wgp_tma plan=true /\ wgp_split plan=false /\
    function_body function=NormalizedRegion header body /\
    wgc_tma_cfg_of plan (normalized_block_arguments header)=Some c /\ wgc_tma_gateb c (WgmmaTf32TmaComposite.wtc_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) (tracked_execution_source context handle) /\
    (forall bo tc,
      bridge_safe (wst0 (wtm_n WgmmaTf32TmaComposite.wtc_rs WgmmaTf32TmaComposite.wtc_ob0 WgmmaTf32TmaComposite.wtc_ob1
                               WgmmaTf32TmaComposite.wtc_sa WgmmaTf32TmaComposite.wtc_sb WgmmaTf32TmaComposite.wtc_vb))
        (solo (wtm_trace WgmmaTf32TmaComposite.wtc_rs WgmmaTf32TmaComposite.wtc_sa WgmmaTf32TmaComposite.wtc_sb WgmmaTf32TmaComposite.wtc_vb bo tc (WgmmaTf32TmaComposite.wtc_kernel c))) /\
      thread_settled (wtm_trace WgmmaTf32TmaComposite.wtc_rs WgmmaTf32TmaComposite.wtc_sa WgmmaTf32TmaComposite.wtc_sb WgmmaTf32TmaComposite.wtc_vb bo tc (WgmmaTf32TmaComposite.wtc_kernel c))).
Proof.
  intros handle include_noalias out Labelled. unfold tracked_emit_native_bounds_tf32_wgmma_composite in Labelled.
  destruct (t3_module_requestedb _);[discriminate|].
  exact (print_contract_bounds_module_checked_with_tf32_wgmma_composite_tma_proved _ _ _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem tracked_wgcs_emit_split_wgmma_proved : forall handle include_noalias out,
  tracked_emit_native_bounds_tf32_wgmma_composite handle include_noalias=(WgcSplitWgmmaAsyncSyncProved,out) ->
  exists function plan header body c text,
    tmc_one_function (tracked_execution_source context handle)=Some function /\ wgp_tma plan=false /\ wgp_split plan=true /\
    function_body function=NormalizedRegion header body /\
    wgc_split_wgmma_cfg_of plan (normalized_block_arguments header)=Some c /\
    wgc_split_wgmma_gateb c (WgmmaTf32SplitComposite.wspc_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) (tracked_execution_source context handle) /\
    (forall bo tc,
      bridge_safe (wst0 (wn WgmmaTf32Composite.wc_rs WgmmaTf32Composite.wc_ob WgmmaTf32Composite.wc_vb))
        (solo (wsp_trace WgmmaTf32Composite.wc_rs WgmmaTf32Composite.wc_vb bo tc (WgmmaTf32SplitComposite.wspc_kernel c))) /\
      thread_settled (wsp_trace WgmmaTf32Composite.wc_rs WgmmaTf32Composite.wc_vb bo tc (WgmmaTf32SplitComposite.wspc_kernel c))).
Proof.
  intros handle include_noalias out Labelled. unfold tracked_emit_native_bounds_tf32_wgmma_composite in Labelled.
  destruct (t3_module_requestedb _);[discriminate|].
  exact (print_contract_bounds_module_checked_with_tf32_wgmma_composite_split_wgmma_proved _ _ _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem tracked_wgcs_emit_split_proved : forall handle include_noalias out,
  tracked_emit_native_bounds_tf32_wgmma_composite handle include_noalias=(WgcSplitTrailProved,out) ->
  exists function plan header body c text,
    tmc_one_function (tracked_execution_source context handle)=Some function /\ function_body function=NormalizedRegion header body /\
    tmc_split_cfg_of plan (normalized_block_arguments header)=Some c /\ tmc_split_gateb c (SplitTf32Composite.sg_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) (tracked_execution_source context handle) /\
    tmc_split_one_role (SplitTf32Composite.sg_kernel c).
Proof.
  intros handle include_noalias out Labelled. unfold tracked_emit_native_bounds_tf32_wgmma_composite in Labelled.
  destruct (t3_module_requestedb _);[discriminate|].
  exact (print_contract_bounds_module_checked_with_tf32_wgmma_composite_split _ _ _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem tracked_wgcs_emit_guarded_proved : forall handle include_noalias out,
  tracked_emit_native_bounds_tf32_wgmma_composite handle include_noalias=(WgcGuardedProved,out) ->
  exists function plan header body c text,
    tmc_one_function (tracked_execution_source context handle)=Some function /\ function_body function=NormalizedRegion header body /\
    tmc_guarded_cfg plan (normalized_block_arguments header)=Some c /\ tmc_gateb c (Tf32MmaComposite.tc_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) (tracked_execution_source context handle) /\
    (forall bo tc, bridge_safe (ring_st0g (S (2*(Tf32MmaComposite.tc_ns c))) (Tf32MmaLayout.tc_nt c)) (solo (vk_trace (Tf32MmaComposite.tc_ns c) (Tf32MmaLayout.tc_nt c) bo tc (Tf32MmaComposite.tc_kernel c))) /\
      thread_settled (vk_trace (Tf32MmaComposite.tc_ns c) (Tf32MmaLayout.tc_nt c) bo tc (Tf32MmaComposite.tc_kernel c))).
Proof.
  intros handle include_noalias out Labelled. unfold tracked_emit_native_bounds_tf32_wgmma_composite in Labelled.
  destruct (t3_module_requestedb _);[discriminate|].
  exact (print_contract_bounds_module_checked_with_tf32_wgmma_composite_guarded _ _ _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem tracked_wgcs_emit_conv_proved : forall handle include_noalias out,
  tracked_emit_native_bounds_tf32_wgmma_composite handle include_noalias=(WgcConvAsyncSyncProved,out) ->
  exists function header body c text,
    tmc_one_function (tracked_execution_source context handle)=Some function /\
    function_body function=NormalizedRegion header body /\
    wcc_gateb c (WgmmaConvComposite.wcc_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) (tracked_execution_source context handle) /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (WgmmaConvComposite.wcc_rp c)) (WgmmaConvComposite.wcc_trace c bo tc T C (WgmmaConvComposite.wcc_kernel c)) /\
      thread_phased (pc_st0 (WgmmaConvComposite.wcc_rp c)) (WgmmaConvComposite.wcc_trace c bo tc T C (WgmmaConvComposite.wcc_kernel c))).
Proof.
  intros handle include_noalias out Labelled. unfold tracked_emit_native_bounds_tf32_wgmma_composite in Labelled.
  destruct (t3_module_requestedb _);[discriminate|].
  exact (print_contract_bounds_module_checked_with_tf32_wgmma_composite_conv_proved _ _ _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem tracked_wgcs_emit_conv_guarded_proved : forall handle include_noalias out,
  tracked_emit_native_bounds_tf32_wgmma_composite handle include_noalias=(WgcConvGuardedAsyncSyncProved,out) ->
  exists function header body c text,
    tmc_one_function (tracked_execution_source context handle)=Some function /\
    function_body function=NormalizedRegion header body /\
    wcg_gateb c (WgmmaConvGuardedComposite.wcg_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) (tracked_execution_source context handle) /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (WgmmaConvGuardedComposite.wcg_rp c)) (WgmmaConvGuardedComposite.wcg_trace c bo tc T C (WgmmaConvGuardedComposite.wcg_kernel c)) /\
      thread_phased (pc_st0 (WgmmaConvGuardedComposite.wcg_rp c)) (WgmmaConvGuardedComposite.wcg_trace c bo tc T C (WgmmaConvGuardedComposite.wcg_kernel c))).
Proof.
  intros handle include_noalias out Labelled. unfold tracked_emit_native_bounds_tf32_wgmma_composite in Labelled.
  destruct (t3_module_requestedb _);[discriminate|].
  exact (print_contract_bounds_module_checked_with_tf32_wgmma_composite_conv_guarded_proved _ _ _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem tracked_wgcs_emit_presplit_proved : forall handle include_noalias out,
  tracked_emit_native_bounds_tf32_wgmma_composite handle include_noalias=(WgcPresplitAsyncSyncProved,out) ->
  exists function header body c text,
    tmc_one_function (tracked_execution_source context handle)=Some function /\
    function_body function=NormalizedRegion header body /\
    wpc_gateb c (WgmmaPresplitComposite.wpc_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) (tracked_execution_source context handle) /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (WgmmaPresplitComposite.wpc_rp c)) (WgmmaPresplitComposite.wpc_trace c bo tc T C (WgmmaPresplitComposite.wpc_kernel c)) /\
      thread_phased (pc_st0 (WgmmaPresplitComposite.wpc_rp c)) (WgmmaPresplitComposite.wpc_trace c bo tc T C (WgmmaPresplitComposite.wpc_kernel c))).
Proof.
  intros handle include_noalias out Labelled. unfold tracked_emit_native_bounds_tf32_wgmma_composite in Labelled.
  destruct (t3_module_requestedb _);[discriminate|].
  exact (print_contract_bounds_module_checked_with_tf32_wgmma_composite_presplit_proved _ _ _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem tracked_wgcs_emit_presplit_inkernel_proved : forall handle include_noalias out,
  tracked_emit_native_bounds_tf32_wgmma_composite handle include_noalias=(WgcPresplitInkernelAsyncSyncProved,out) ->
  exists function header body c text,
    tmc_one_function (tracked_execution_source context handle)=Some function /\
    function_body function=NormalizedRegion header body /\
    wpic_gateb c (WgmmaPresplitComposite.wpic_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) (tracked_execution_source context handle) /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (WgmmaPresplitComposite.wpic_rp c)) (WgmmaPresplitComposite.wpic_trace c bo tc T C (WgmmaPresplitComposite.wpic_kernel c)) /\
      thread_phased (pc_st0 (WgmmaPresplitComposite.wpic_rp c)) (WgmmaPresplitComposite.wpic_trace c bo tc T C (WgmmaPresplitComposite.wpic_kernel c))).
Proof.
  intros handle include_noalias out Labelled. unfold tracked_emit_native_bounds_tf32_wgmma_composite in Labelled.
  destruct (t3_module_requestedb _);[discriminate|].
  exact (print_contract_bounds_module_checked_with_tf32_wgmma_composite_presplit_inkernel_proved _ _ _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem tracked_wgcs_emit_wide_proved : forall handle include_noalias out,
  tracked_emit_native_bounds_tf32_wgmma_composite handle include_noalias=(WgcWideAsyncSyncProved,out) ->
  exists function c text,
    tmc_one_function (tracked_execution_source context handle)=Some function /\
    WgmmaWideComposite.wwc_clustered c=false /\
    wwc_gateb c (WgmmaWideComposite.wwc_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) (tracked_execution_source context handle) /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (tr_st0 (WgmmaWideComposite.wwc_tp c)) (WgmmaWideComposite.wwc_trace c bo tc T C (WgmmaWideComposite.wwc_kernel c)) /\
      thread_phased (tr_st0 (WgmmaWideComposite.wwc_tp c)) (WgmmaWideComposite.wwc_trace c bo tc T C (WgmmaWideComposite.wwc_kernel c))).
Proof.
  intros handle include_noalias out Labelled. unfold tracked_emit_native_bounds_tf32_wgmma_composite in Labelled.
  destruct (t3_module_requestedb _);[discriminate|].
  exact (print_contract_bounds_module_checked_with_tf32_wgmma_composite_wide_proved _ _ _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem tracked_wgcs_emit_wide_cluster_proved : forall handle include_noalias out,
  tracked_emit_native_bounds_tf32_wgmma_composite handle include_noalias=(WgcWideClusterAsyncSyncProved,out) ->
  exists function c text,
    tmc_one_function (tracked_execution_source context handle)=Some function /\
    WgmmaWideComposite.wwc_clustered c=true /\
    wwc_gateb c (WgmmaWideComposite.wwc_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) (tracked_execution_source context handle) /\
    (forall bo tc T C, (1 <= C)%nat ->
      cluster_wf (tr_layout (WgmmaWideComposite.wwc_tp c)) (WgmmaWideComposite.wwc_role_lists c bo tc T C (WgmmaWideComposite.wwc_kernel c)) /\
      cluster_safe (tr_st0 (WgmmaWideComposite.wwc_tp c)) (WgmmaWideComposite.wwc_trace c bo tc T C (WgmmaWideComposite.wwc_kernel c)) /\
      cluster_phased_mc (tr_st0 (WgmmaWideComposite.wwc_tp c)) (WgmmaWideComposite.wwc_trace c bo tc T C (WgmmaWideComposite.wwc_kernel c)) /\
      exists tr, cluster_phased_run_mc (tr_st0 (WgmmaWideComposite.wwc_tp c)) (WgmmaWideComposite.wwc_trace c bo tc T C (WgmmaWideComposite.wwc_kernel c)) tr /\
        forall t r i a m, ctreach tr_threads (WgmmaWideComposite.wwc_trace c bo tc T C (WgmmaWideComposite.wwc_kernel c)) t ->
          (i < tr_threads r)%nat -> nth_error (WgmmaWideComposite.wwc_trace c bo tc T C (WgmmaWideComposite.wwc_kernel c) r) (tm_pc t r i) = Some a ->
          lead_only a = false \/ i = 0%nat -> cluster_act_mbar a = Some m -> ctact t r i a <> None ->
          match a with
          | ActMbarTryWait _ _ _ _ => (run_phase tr r (tm_pc t r i) <= tm_phase t m)%nat
          | _ => tm_phase t m = run_phase tr r (tm_pc t r i)
          end).
Proof.
  intros handle include_noalias out Labelled. unfold tracked_emit_native_bounds_tf32_wgmma_composite in Labelled.
  destruct (t3_module_requestedb _);[discriminate|].
  exact (print_contract_bounds_module_checked_with_tf32_wgmma_composite_wide_cluster_proved _ _ _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.
End WgmmaComposite.

Definition source_api_emit_native_bounds_tf32_wgmma_composite target session (handle:source_handle target session) include_noalias :=
  if t3_module_requestedb (stage_source _ _ _ _ _ handle) then (WgcLegacy,None) else
  print_contract_bounds_module_checked_with_tf32_wgmma_composite (target_capableb capability_wgmma target) (source_tf32_wgmma_tma_targetb target)
    (Some (source_api_native_origin target session))
    (match config_address_width (source_contract_memory target) GlobalDomain with Index32=>32 | Index64=>64 end%Z)
    (baseline_vector_transport (selected_contract target)) (baseline_floating (selected_contract target)) (source_contract_index target) include_noalias
    (checked_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle)) (session_schema _ session) (stage_source _ _ _ _ _ handle).

Theorem wgcs_emit_legacy : forall target session (handle:source_handle target session) include_noalias out,
  source_api_emit_native_bounds_tf32_wgmma_composite target session handle include_noalias=(WgcLegacy,out) ->
  out=source_api_emit_native_bounds_tf32 target session handle include_noalias.
Proof.
  intros target session handle include_noalias out Labelled. unfold source_api_emit_native_bounds_tf32_wgmma_composite in Labelled.
  unfold source_api_emit_native_bounds_tf32.
  destruct (t3_module_requestedb _);[injection Labelled as <-;reflexivity|].
  exact (print_contract_bounds_module_checked_with_tf32_wgmma_composite_legacy _ _ _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem wgcs_emit_proved : forall target session (handle:source_handle target session) include_noalias out,
  source_api_emit_native_bounds_tf32_wgmma_composite target session handle include_noalias=(WgcAsyncSyncProved,out) ->
  exists function plan header body c text,
    tmc_one_function (stage_source _ _ _ _ _ handle)=Some function /\ wgp_tma plan=false /\ wgp_split plan=false /\
    function_body function=NormalizedRegion header body /\
    wgc_cfg_of plan (normalized_block_arguments header)=Some c /\ wgc_gateb c (WgmmaTf32Composite.wc_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) (stage_source _ _ _ _ _ handle) /\
    (forall bo tc, bridge_safe (wst0 (wn WgmmaTf32Composite.wc_rs WgmmaTf32Composite.wc_ob WgmmaTf32Composite.wc_vb))
        (solo (wk_trace WgmmaTf32Composite.wc_rs WgmmaTf32Composite.wc_vb bo tc (WgmmaTf32Composite.wc_kernel c))) /\
      thread_settled (wk_trace WgmmaTf32Composite.wc_rs WgmmaTf32Composite.wc_vb bo tc (WgmmaTf32Composite.wc_kernel c))).
Proof.
  intros target session handle include_noalias out Labelled. unfold source_api_emit_native_bounds_tf32_wgmma_composite in Labelled.
  destruct (t3_module_requestedb _);[discriminate|].
  exact (print_contract_bounds_module_checked_with_tf32_wgmma_composite_proved _ _ _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem wgcs_emit_tma_proved : forall target session (handle:source_handle target session) include_noalias out,
  source_api_emit_native_bounds_tf32_wgmma_composite target session handle include_noalias=(WgcTmaAsyncSyncProved,out) ->
  exists function plan header body c text,
    tmc_one_function (stage_source _ _ _ _ _ handle)=Some function /\ wgp_tma plan=true /\ wgp_split plan=false /\
    function_body function=NormalizedRegion header body /\
    wgc_tma_cfg_of plan (normalized_block_arguments header)=Some c /\ wgc_tma_gateb c (WgmmaTf32TmaComposite.wtc_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) (stage_source _ _ _ _ _ handle) /\
    (forall bo tc,
      bridge_safe (wst0 (wtm_n WgmmaTf32TmaComposite.wtc_rs WgmmaTf32TmaComposite.wtc_ob0 WgmmaTf32TmaComposite.wtc_ob1
                               WgmmaTf32TmaComposite.wtc_sa WgmmaTf32TmaComposite.wtc_sb WgmmaTf32TmaComposite.wtc_vb))
        (solo (wtm_trace WgmmaTf32TmaComposite.wtc_rs WgmmaTf32TmaComposite.wtc_sa WgmmaTf32TmaComposite.wtc_sb WgmmaTf32TmaComposite.wtc_vb bo tc (WgmmaTf32TmaComposite.wtc_kernel c))) /\
      thread_settled (wtm_trace WgmmaTf32TmaComposite.wtc_rs WgmmaTf32TmaComposite.wtc_sa WgmmaTf32TmaComposite.wtc_sb WgmmaTf32TmaComposite.wtc_vb bo tc (WgmmaTf32TmaComposite.wtc_kernel c))).
Proof.
  intros target session handle include_noalias out Labelled. unfold source_api_emit_native_bounds_tf32_wgmma_composite in Labelled.
  destruct (t3_module_requestedb _);[discriminate|].
  exact (print_contract_bounds_module_checked_with_tf32_wgmma_composite_tma_proved _ _ _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem wgcs_emit_split_wgmma_proved : forall target session (handle:source_handle target session) include_noalias out,
  source_api_emit_native_bounds_tf32_wgmma_composite target session handle include_noalias=(WgcSplitWgmmaAsyncSyncProved,out) ->
  exists function plan header body c text,
    tmc_one_function (stage_source _ _ _ _ _ handle)=Some function /\ wgp_tma plan=false /\ wgp_split plan=true /\
    function_body function=NormalizedRegion header body /\
    wgc_split_wgmma_cfg_of plan (normalized_block_arguments header)=Some c /\
    wgc_split_wgmma_gateb c (WgmmaTf32SplitComposite.wspc_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) (stage_source _ _ _ _ _ handle) /\
    (forall bo tc,
      bridge_safe (wst0 (wn WgmmaTf32Composite.wc_rs WgmmaTf32Composite.wc_ob WgmmaTf32Composite.wc_vb))
        (solo (wsp_trace WgmmaTf32Composite.wc_rs WgmmaTf32Composite.wc_vb bo tc (WgmmaTf32SplitComposite.wspc_kernel c))) /\
      thread_settled (wsp_trace WgmmaTf32Composite.wc_rs WgmmaTf32Composite.wc_vb bo tc (WgmmaTf32SplitComposite.wspc_kernel c))).
Proof.
  intros target session handle include_noalias out Labelled. unfold source_api_emit_native_bounds_tf32_wgmma_composite in Labelled.
  destruct (t3_module_requestedb _);[discriminate|].
  exact (print_contract_bounds_module_checked_with_tf32_wgmma_composite_split_wgmma_proved _ _ _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem wgcs_emit_split_proved : forall target session (handle:source_handle target session) include_noalias out,
  source_api_emit_native_bounds_tf32_wgmma_composite target session handle include_noalias=(WgcSplitTrailProved,out) ->
  exists function plan header body c text,
    tmc_one_function (stage_source _ _ _ _ _ handle)=Some function /\ function_body function=NormalizedRegion header body /\
    tmc_split_cfg_of plan (normalized_block_arguments header)=Some c /\ tmc_split_gateb c (SplitTf32Composite.sg_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) (stage_source _ _ _ _ _ handle) /\
    tmc_split_one_role (SplitTf32Composite.sg_kernel c).
Proof.
  intros target session handle include_noalias out Labelled. unfold source_api_emit_native_bounds_tf32_wgmma_composite in Labelled.
  destruct (t3_module_requestedb _);[discriminate|].
  exact (print_contract_bounds_module_checked_with_tf32_wgmma_composite_split _ _ _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem wgcs_emit_guarded_proved : forall target session (handle:source_handle target session) include_noalias out,
  source_api_emit_native_bounds_tf32_wgmma_composite target session handle include_noalias=(WgcGuardedProved,out) ->
  exists function plan header body c text,
    tmc_one_function (stage_source _ _ _ _ _ handle)=Some function /\ function_body function=NormalizedRegion header body /\
    tmc_guarded_cfg plan (normalized_block_arguments header)=Some c /\ tmc_gateb c (Tf32MmaComposite.tc_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) (stage_source _ _ _ _ _ handle) /\
    (forall bo tc, bridge_safe (ring_st0g (S (2*(Tf32MmaComposite.tc_ns c))) (Tf32MmaLayout.tc_nt c)) (solo (vk_trace (Tf32MmaComposite.tc_ns c) (Tf32MmaLayout.tc_nt c) bo tc (Tf32MmaComposite.tc_kernel c))) /\
      thread_settled (vk_trace (Tf32MmaComposite.tc_ns c) (Tf32MmaLayout.tc_nt c) bo tc (Tf32MmaComposite.tc_kernel c))).
Proof.
  intros target session handle include_noalias out Labelled. unfold source_api_emit_native_bounds_tf32_wgmma_composite in Labelled.
  destruct (t3_module_requestedb _);[discriminate|].
  exact (print_contract_bounds_module_checked_with_tf32_wgmma_composite_guarded _ _ _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem wgcs_emit_conv_proved : forall target session (handle:source_handle target session) include_noalias out,
  source_api_emit_native_bounds_tf32_wgmma_composite target session handle include_noalias=(WgcConvAsyncSyncProved,out) ->
  exists function header body c text,
    tmc_one_function (stage_source _ _ _ _ _ handle)=Some function /\
    function_body function=NormalizedRegion header body /\
    wcc_gateb c (WgmmaConvComposite.wcc_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) (stage_source _ _ _ _ _ handle) /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (WgmmaConvComposite.wcc_rp c)) (WgmmaConvComposite.wcc_trace c bo tc T C (WgmmaConvComposite.wcc_kernel c)) /\
      thread_phased (pc_st0 (WgmmaConvComposite.wcc_rp c)) (WgmmaConvComposite.wcc_trace c bo tc T C (WgmmaConvComposite.wcc_kernel c))).
Proof.
  intros target session handle include_noalias out Labelled. unfold source_api_emit_native_bounds_tf32_wgmma_composite in Labelled.
  destruct (t3_module_requestedb _);[discriminate|].
  exact (print_contract_bounds_module_checked_with_tf32_wgmma_composite_conv_proved _ _ _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem wgcs_emit_conv_guarded_proved : forall target session (handle:source_handle target session) include_noalias out,
  source_api_emit_native_bounds_tf32_wgmma_composite target session handle include_noalias=(WgcConvGuardedAsyncSyncProved,out) ->
  exists function header body c text,
    tmc_one_function (stage_source _ _ _ _ _ handle)=Some function /\
    function_body function=NormalizedRegion header body /\
    wcg_gateb c (WgmmaConvGuardedComposite.wcg_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) (stage_source _ _ _ _ _ handle) /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (WgmmaConvGuardedComposite.wcg_rp c)) (WgmmaConvGuardedComposite.wcg_trace c bo tc T C (WgmmaConvGuardedComposite.wcg_kernel c)) /\
      thread_phased (pc_st0 (WgmmaConvGuardedComposite.wcg_rp c)) (WgmmaConvGuardedComposite.wcg_trace c bo tc T C (WgmmaConvGuardedComposite.wcg_kernel c))).
Proof.
  intros target session handle include_noalias out Labelled. unfold source_api_emit_native_bounds_tf32_wgmma_composite in Labelled.
  destruct (t3_module_requestedb _);[discriminate|].
  exact (print_contract_bounds_module_checked_with_tf32_wgmma_composite_conv_guarded_proved _ _ _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem wgcs_emit_presplit_proved : forall target session (handle:source_handle target session) include_noalias out,
  source_api_emit_native_bounds_tf32_wgmma_composite target session handle include_noalias=(WgcPresplitAsyncSyncProved,out) ->
  exists function header body c text,
    tmc_one_function (stage_source _ _ _ _ _ handle)=Some function /\
    function_body function=NormalizedRegion header body /\
    wpc_gateb c (WgmmaPresplitComposite.wpc_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) (stage_source _ _ _ _ _ handle) /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (WgmmaPresplitComposite.wpc_rp c)) (WgmmaPresplitComposite.wpc_trace c bo tc T C (WgmmaPresplitComposite.wpc_kernel c)) /\
      thread_phased (pc_st0 (WgmmaPresplitComposite.wpc_rp c)) (WgmmaPresplitComposite.wpc_trace c bo tc T C (WgmmaPresplitComposite.wpc_kernel c))).
Proof.
  intros target session handle include_noalias out Labelled. unfold source_api_emit_native_bounds_tf32_wgmma_composite in Labelled.
  destruct (t3_module_requestedb _);[discriminate|].
  exact (print_contract_bounds_module_checked_with_tf32_wgmma_composite_presplit_proved _ _ _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem wgcs_emit_presplit_inkernel_proved : forall target session (handle:source_handle target session) include_noalias out,
  source_api_emit_native_bounds_tf32_wgmma_composite target session handle include_noalias=(WgcPresplitInkernelAsyncSyncProved,out) ->
  exists function header body c text,
    tmc_one_function (stage_source _ _ _ _ _ handle)=Some function /\
    function_body function=NormalizedRegion header body /\
    wpic_gateb c (WgmmaPresplitComposite.wpic_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) (stage_source _ _ _ _ _ handle) /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (WgmmaPresplitComposite.wpic_rp c)) (WgmmaPresplitComposite.wpic_trace c bo tc T C (WgmmaPresplitComposite.wpic_kernel c)) /\
      thread_phased (pc_st0 (WgmmaPresplitComposite.wpic_rp c)) (WgmmaPresplitComposite.wpic_trace c bo tc T C (WgmmaPresplitComposite.wpic_kernel c))).
Proof.
  intros target session handle include_noalias out Labelled. unfold source_api_emit_native_bounds_tf32_wgmma_composite in Labelled.
  destruct (t3_module_requestedb _);[discriminate|].
  exact (print_contract_bounds_module_checked_with_tf32_wgmma_composite_presplit_inkernel_proved _ _ _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem wgcs_emit_wide_proved : forall target session (handle:source_handle target session) include_noalias out,
  source_api_emit_native_bounds_tf32_wgmma_composite target session handle include_noalias=(WgcWideAsyncSyncProved,out) ->
  exists function c text,
    tmc_one_function (stage_source _ _ _ _ _ handle)=Some function /\
    WgmmaWideComposite.wwc_clustered c=false /\
    wwc_gateb c (WgmmaWideComposite.wwc_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) (stage_source _ _ _ _ _ handle) /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (tr_st0 (WgmmaWideComposite.wwc_tp c)) (WgmmaWideComposite.wwc_trace c bo tc T C (WgmmaWideComposite.wwc_kernel c)) /\
      thread_phased (tr_st0 (WgmmaWideComposite.wwc_tp c)) (WgmmaWideComposite.wwc_trace c bo tc T C (WgmmaWideComposite.wwc_kernel c))).
Proof.
  intros target session handle include_noalias out Labelled. unfold source_api_emit_native_bounds_tf32_wgmma_composite in Labelled.
  destruct (t3_module_requestedb _);[discriminate|].
  exact (print_contract_bounds_module_checked_with_tf32_wgmma_composite_wide_proved _ _ _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem wgcs_emit_wide_cluster_proved : forall target session (handle:source_handle target session) include_noalias out,
  source_api_emit_native_bounds_tf32_wgmma_composite target session handle include_noalias=(WgcWideClusterAsyncSyncProved,out) ->
  exists function c text,
    tmc_one_function (stage_source _ _ _ _ _ handle)=Some function /\
    WgmmaWideComposite.wwc_clustered c=true /\
    wwc_gateb c (WgmmaWideComposite.wwc_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) (stage_source _ _ _ _ _ handle) /\
    (forall bo tc T C, (1 <= C)%nat ->
      cluster_wf (tr_layout (WgmmaWideComposite.wwc_tp c)) (WgmmaWideComposite.wwc_role_lists c bo tc T C (WgmmaWideComposite.wwc_kernel c)) /\
      cluster_safe (tr_st0 (WgmmaWideComposite.wwc_tp c)) (WgmmaWideComposite.wwc_trace c bo tc T C (WgmmaWideComposite.wwc_kernel c)) /\
      cluster_phased_mc (tr_st0 (WgmmaWideComposite.wwc_tp c)) (WgmmaWideComposite.wwc_trace c bo tc T C (WgmmaWideComposite.wwc_kernel c)) /\
      exists tr, cluster_phased_run_mc (tr_st0 (WgmmaWideComposite.wwc_tp c)) (WgmmaWideComposite.wwc_trace c bo tc T C (WgmmaWideComposite.wwc_kernel c)) tr /\
        forall t r i a m, ctreach tr_threads (WgmmaWideComposite.wwc_trace c bo tc T C (WgmmaWideComposite.wwc_kernel c)) t ->
          (i < tr_threads r)%nat -> nth_error (WgmmaWideComposite.wwc_trace c bo tc T C (WgmmaWideComposite.wwc_kernel c) r) (tm_pc t r i) = Some a ->
          lead_only a = false \/ i = 0%nat -> cluster_act_mbar a = Some m -> ctact t r i a <> None ->
          match a with
          | ActMbarTryWait _ _ _ _ => (run_phase tr r (tm_pc t r i) <= tm_phase t m)%nat
          | _ => tm_phase t m = run_phase tr r (tm_pc t r i)
          end).
Proof.
  intros target session handle include_noalias out Labelled. unfold source_api_emit_native_bounds_tf32_wgmma_composite in Labelled.
  destruct (t3_module_requestedb _);[discriminate|].
  exact (print_contract_bounds_module_checked_with_tf32_wgmma_composite_wide_cluster_proved _ _ _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.
