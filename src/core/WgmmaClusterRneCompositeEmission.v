(** * The 2-CTA Cluster Direct-RNE & Strided-Reduction [wgmma] Emission Wrappers (KCert #1702 / Wave 3 Slice 4)

    Labelled emission wrappers for:
    - [WgmmaTmaRnePointwise] ([wide_tma_rne]):
      * [WcrClusterAsyncSyncProved] on all 2-CTA clustered schedules (row-cluster wide/narrow,
        half-rows 256-thread, column-cluster, 3-/4-/6-stage rings, optional TMA bulk store,
        optional column-first raster), proved via [WgmmaClusterRneCompositePrinter.wcrc_emit_tma_rne_proved];
      * [WcrAsyncSyncProved] on 1-CTA unclustered midshape ([local_tma = true]), proved via
        [WgmmaClusterRneCompositePrinter.wcrc_emit_tma_rne_local_proved];
    - [WgmmaStridedReductionFusion] ([fused_leaf]):
      * [WcrClusterAsyncSyncProved] on all 2-CTA clustered strided-reduction schedules (multi-step
        reduction loop with vectorized [LDS.128]/[STS.128] consumer-private carry buffers), proved
        via [WgmmaClusterRneCompositePrinter.wcrc_emit_strided_red_proved].

    Both wrappers return the matching symmetric TMA tensor maps alongside the emitted MLIR module,
    and fall back identically to the legacy printer ([WcrLegacy]) if any gate check refuses. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.machine Require Import EpochState EpochStep OrderedTileGemm.
From Kcert.Spec.target Require Import PtxEpochSched PtxMbarPhases PtxEpochBridge
  PtxClusterSched PtxClusterWf PtxClusterPhases.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.staged Require Import NvvmOps PhasedRingDef AsyncWgmmaPhasedKernel
  ClusterLower ClusterPhaseSoundMc ClusterDirectDef AsyncWgmmaClusterKernel
  WgmmaRnaDirectComposite WgmmaClusterRneComposite.
From Kcert.Emit Require Import NormalizedPrinter WgmmaTf32GemmPrinter WgmmaWideGemmPrinter
  WgmmaRnaDirectPrinter WgmmaRnaDirectCompositePrinter WgmmaClusterRneCompositePrinter.
From Kcert.Core Require Import WgmmaWidePointwiseFusion WgmmaTmaRnePointwise
  WgmmaStridedReductionFusion.
Import ListNotations.
Open Scope string_scope.

Inductive wcr_label := WcrClusterAsyncSyncProved | WcrAsyncSyncProved | WcrLegacy.

Definition wcr_read_extents (reads : list gfw_view) : list (nat * Z) :=
  map (fun v => (gfw_view_id v, tc_fast_z (gfw_view_words v))) reads.

(** ** 1. [wide_tma_rne] labelled emission *)

Definition gfr_labelled_native_with_transport (plan : gfw_plan) (store col_first unroll : bool)
    (register_ring : option bool) (local_tma : bool) : wcr_label * option string * list wg_tma_map :=
  let wide := gfw_rebind (gfw_gemm plan) in
  let legacy_maps :=
    match register_ring with
    | Some _ => gfr_maps_register_ring plan
    | None => gfr_maps_with_store plan store
    end in
  let supported :=
    match register_ring with
    | Some _ => wd_rne_six_stageb wide && negb store && negb col_first && negb unroll && negb local_tma
    | None => negb local_tma || (wd_midshape_unclusteredb wide && negb store && negb col_first)
    end in
  if negb supported || gfr_schedule_refused wide store col_first unroll then
    (WcrLegacy, None, legacy_maps)
  else
    let reads := wcr_read_extents (gfw_reads plan) in
    let entry := match register_ring with Some _ => gfr_register_ring_entry | None => gfr_entry end in
    if local_tma then
      match wcrc_emit_tma_rne_local entry wide reads (gfw_tail plan) with
      | Some text => (WcrAsyncSyncProved, Some text, legacy_maps)
      | None => (WcrLegacy, None, legacy_maps)
      end
    else
      let six_stage := match register_ring with Some true => true | _ => false end in
      let half_rows := wd_half_rows wide in
      let col_cluster := negb half_rows && wd_cluster_columns wide in
      let use_store := match register_ring with Some _ => false | None => wd_rne_stores wide store end in
      let proved_maps := wcrc_tma_maps wide half_rows col_cluster use_store in
      match wcrc_emit_tma_rne entry wide use_store
              col_first six_stage reads (gfw_tail plan) with
      | Some text => (WcrClusterAsyncSyncProved, Some text, proved_maps)
      | None => (WcrLegacy, None, legacy_maps)
      end.

Definition gfr_labelled_native_with_operand_ring (plan : gfw_plan) (store col_first unroll : bool)
    (register_ring : option bool) : wcr_label * option string * list wg_tma_map :=
  gfr_labelled_native_with_transport plan store col_first unroll register_ring false.

Definition gfr_labelled_native_local_tma (plan : gfw_plan) (unroll : bool)
    : wcr_label * option string * list wg_tma_map :=
  gfr_labelled_native_with_transport plan false false unroll None true.

(** ** 2. [fused_leaf] ([WgmmaStridedReductionFusion]) labelled emission *)

Definition gr_labelled_native (plan : gr_plan) : wcr_label * option string * list wg_tma_map :=
  let wide := gr_narrow (gr_gemm plan) in
  let reads := wcr_read_extents (gr_reads plan) in
  if wd_cluster_columns wide then
    (WcrLegacy, None, gr_tensor_maps plan)
  else
    let proved_maps := wcrc_tma_maps wide false false false in
    match wcrc_emit_strided_red gr_entry wide (gr_leaves plan) (gr_steps plan) (gr_extent plan)
            reads (gr_leaf plan) with
    | Some text => (WcrClusterAsyncSyncProved, Some text, proved_maps)
    | None => (WcrLegacy, None, gr_tensor_maps plan)
    end.

(** ** 3. Soundness & legacy-fallback theorems *)

Theorem gfr_labelled_native_cluster_proved : forall plan store col_first unroll reg_ring local_tma text maps,
  gfr_labelled_native_with_transport plan store col_first unroll reg_ring local_tma =
    (WcrClusterAsyncSyncProved, Some text, maps) ->
  exists c,
    wcrc_gateb c (wcr_kernel c) = true /\
    (forall bo tc T C, (1 <= C)%nat ->
      cluster_wf (wcr_layout c) (wcr_role_lists c bo tc T C (wcr_kernel c)) /\
      cluster_safe (cld_st0 (wcr_cp c)) (wcr_trace c bo tc T C (wcr_kernel c)) /\
      cluster_phased_mc (cld_st0 (wcr_cp c)) (wcr_trace c bo tc T C (wcr_kernel c)) /\
      exists tr, cluster_phased_run_mc (cld_st0 (wcr_cp c)) (wcr_trace c bo tc T C (wcr_kernel c)) tr /\
        forall t r i a m, ctreach cld_threads (wcr_trace c bo tc T C (wcr_kernel c)) t ->
          (i < cld_threads r)%nat -> nth_error (wcr_trace c bo tc T C (wcr_kernel c) r) (tm_pc t r i) = Some a ->
          lead_only a = false \/ i = 0%nat -> cluster_act_mbar a = Some m -> ctact t r i a <> None ->
          match a with
          | ActMbarTryWait _ _ _ _ => (run_phase tr r (tm_pc t r i) <= tm_phase t m)%nat
          | _ => tm_phase t m = run_phase tr r (tm_pc t r i)
          end).
Proof.
  intros plan store col_first unroll reg_ring local_tma text maps H.
  unfold gfr_labelled_native_with_transport in H.
  destruct (negb _ || gfr_schedule_refused _ _ _ _); [discriminate|].
  destruct local_tma; [destruct (wcrc_emit_tma_rne_local _ _ _ _); discriminate|].
  destruct (wcrc_emit_tma_rne _ _ _ _ _ _ _) as [t|] eqn:E; [|discriminate].
  injection H as <- _; destruct (wcrc_emit_tma_rne_proved _ _ _ _ _ _ _ _ E) as (c & _ & Hg & _ & Hs).
  exists c; auto.
Qed.

Theorem gfr_labelled_native_local_proved : forall plan store col_first unroll reg_ring local_tma text maps,
  gfr_labelled_native_with_transport plan store col_first unroll reg_ring local_tma =
    (WcrAsyncSyncProved, Some text, maps) ->
  exists c,
    wrdc_gateb c (wrd_kernel c) = true /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (wrd_rp c)) (wrd_trace c bo tc T C (wrd_kernel c)) /\
      thread_phased (pc_st0 (wrd_rp c)) (wrd_trace c bo tc T C (wrd_kernel c))).
Proof.
  intros plan store col_first unroll reg_ring local_tma text maps H.
  unfold gfr_labelled_native_with_transport in H.
  destruct (negb _ || gfr_schedule_refused _ _ _ _); [discriminate|].
  destruct local_tma; [|destruct (wcrc_emit_tma_rne _ _ _ _ _ _ _); discriminate].
  destruct (wcrc_emit_tma_rne_local _ _ _ _) as [t|] eqn:E; [|discriminate].
  injection H as <- _; destruct (wcrc_emit_tma_rne_local_proved _ _ _ _ _ E) as (c & _ & Hg & _ & Hs).
  exists c; auto.
Qed.

Theorem gr_labelled_native_cluster_proved : forall plan text maps,
  gr_labelled_native plan = (WcrClusterAsyncSyncProved, Some text, maps) ->
  exists c,
    wcrc_gateb c (wcr_kernel c) = true /\
    (forall bo tc T C, (1 <= C)%nat ->
      cluster_wf (wcr_layout c) (wcr_role_lists c bo tc T C (wcr_kernel c)) /\
      cluster_safe (cld_st0 (wcr_cp c)) (wcr_trace c bo tc T C (wcr_kernel c)) /\
      cluster_phased_mc (cld_st0 (wcr_cp c)) (wcr_trace c bo tc T C (wcr_kernel c)) /\
      exists tr, cluster_phased_run_mc (cld_st0 (wcr_cp c)) (wcr_trace c bo tc T C (wcr_kernel c)) tr /\
        forall t r i a m, ctreach cld_threads (wcr_trace c bo tc T C (wcr_kernel c)) t ->
          (i < cld_threads r)%nat -> nth_error (wcr_trace c bo tc T C (wcr_kernel c) r) (tm_pc t r i) = Some a ->
          lead_only a = false \/ i = 0%nat -> cluster_act_mbar a = Some m -> ctact t r i a <> None ->
          match a with
          | ActMbarTryWait _ _ _ _ => (run_phase tr r (tm_pc t r i) <= tm_phase t m)%nat
          | _ => tm_phase t m = run_phase tr r (tm_pc t r i)
          end).
Proof.
  intros plan text maps H; unfold gr_labelled_native in H.
  destruct (wd_cluster_columns _); [discriminate|].
  destruct (wcrc_emit_strided_red _ _ _ _ _ _ _) as [t|] eqn:E; [|discriminate].
  injection H as <- _; destruct (wcrc_emit_strided_red_proved _ _ _ _ _ _ _ _ E) as (c & _ & Hg & _ & Hs).
  exists c; auto.
Qed.

Theorem gr_labelled_native_legacy : forall plan out maps,
  gr_labelled_native plan = (WcrLegacy, out, maps) ->
  out = None /\ maps = gr_tensor_maps plan.
Proof.
  intros plan out maps H; unfold gr_labelled_native in H.
  destruct (wd_cluster_columns (gr_narrow (gr_gemm plan))) eqn:Ecol.
  - injection H as <- <-; split; reflexivity.
  - destruct (wcrc_emit_strided_red _ _ _ _ _ _ _); [discriminate|].
    injection H as <- <-; split; reflexivity.
Qed.
