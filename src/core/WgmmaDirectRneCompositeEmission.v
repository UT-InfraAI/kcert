(** * The async-sync-proved Hopper S3 direct-RNE [wgmma] emission wrappers (KCert #1706 Wave 3 Slice 2)

    Labelled wrappers for all [WgmmaRnaDirectCompositePrinter] routes on [h100@v0]:
    - [drg_labelled_native] / [drg_labelled_native_with_store] / [drg_labelled_native_with_schedule] /
      [drg_labelled_native_with_unroll] / [drg_labelled_native_six_stage] ([direct_rne]);
    - [drg_rs_labelled_native] ([direct_rne] RS / NT);
    - [dre_labelled_native] ([direct_rne_epilogue] SS);
    - [drer_labelled_native] ([direct_rne_epilogue] RS);
    - [drg_tn_split_labelled_native] ([direct_rne] / [direct_rne_epilogue] [split_k] partials);
    - [drg_stream_gemm_labelled_native] ([weight_stream_rne]).

    Each wrapper returns [WrdAsyncSyncProved] when [WgmmaRnaDirectCompositePrinter.wrdc_emit_module]
    passes its gate (proving [bridge_safe /\ thread_phased] via [PhasedKnow.pc_program_sound]);
    legacy direct-RNE inline-PTX printers have been retired (#1706 Wave 3). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.machine Require Import EpochState EpochStep OrderedTileGemm.
From Kcert.Spec.target Require Import PtxEpochSched PtxMbarPhases PtxEpochBridge.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.ordered_gemm Require Import GemmRecipe.
From Kcert.Analyses.staged Require Import NvvmOps PhasedRingDef AsyncWgmmaPhasedKernel WgmmaRnaDirectComposite.
From Kcert.Emit Require Import NormalizedPrinter WgmmaWideGemmPrinter WgmmaRnaDirectPrinter
  WgmmaRnaDirectCompositePrinter.
From Kcert.Core Require Import WgmmaWidePointwiseFusion WgmmaOrderedRowPlan
  WgmmaDirectRneGemm WgmmaDirectRneGemmRs WgmmaTmaRnePointwise.
Import ListNotations.
Open Scope string_scope.

Inductive wrd_label := WrdAsyncSyncProved | WrdLegacy.

Definition wrd_read_extents (reads : list gfw_view) : list (nat * Z) :=
  map (fun v => (gfw_view_id v, tc_fast_z (gfw_view_words v))) reads.

(** ** 1. [direct_rne] SS routes *)

Definition drg_labelled_native_with_store (plan : drg_plan) (store : bool) : wrd_label * string :=
  let wide := gfw_rebind (drg_wide plan) in
  match wrdc_emit_module orp_gemm_entry false wide store false false 0 None [] None with
  | Some text => (WrdAsyncSyncProved, text)
  | None => (WrdLegacy, "")
  end.

Definition drg_labelled_native (plan : drg_plan) : wrd_label * string :=
  drg_labelled_native_with_store plan false.

Definition drg_labelled_native_with_schedule (plan : drg_plan) (store col_first unroll : bool)
    : wrd_label * option string :=
  let wide := gfw_rebind (drg_wide plan) in
  if gfr_schedule_refused wide store col_first unroll then (WrdLegacy, None)
  else
    match wrdc_emit_module orp_gemm_entry false wide store col_first false 0 None [] None with
    | Some text => (WrdAsyncSyncProved, Some text)
    | None => (WrdLegacy, None)
    end.

Definition drg_labelled_native_with_unroll (plan : drg_plan) (store : bool) : wrd_label * option string :=
  let wide := drg_wide plan in
  if wd_rne_unrollb wide (wd_rne_stores wide store) then
    match wrdc_emit_module orp_gemm_entry false (gfw_rebind wide) store false false 0 None [] None with
    | Some text => (WrdAsyncSyncProved, Some text)
    | None => (WrdLegacy, None)
    end
  else (WrdLegacy, None).

Definition drg_labelled_native_six_stage (plan : drg_plan) : wrd_label * option string :=
  if wd_rne_six_stageb (drg_wide plan) then
    match wrdc_emit_module orp_gemm_entry false (gfw_rebind (drg_wide plan)) false false false 0 None [] None with
    | Some text => (WrdAsyncSyncProved, Some text)
    | None => (WrdLegacy, None)
    end
  else (WrdLegacy, None).

(** ** 1b. [direct_rne] RS / NT route *)

Definition drg_rs_labelled_native (plan : drg_rs_plan) : wrd_label * option string :=
  let wide := gfw_rebind (drg_wide (drgr_base plan)) in
  match wrdc_emit_module drg_rs_entry true wide false true (drgr_swap plan) 0 None [] None with
  | Some text => (WrdAsyncSyncProved, Some text)
  | None => (WrdLegacy, None)
  end.

(** ** 2. [direct_rne_epilogue] SS route *)

Definition dre_labelled_native (plan : drg_epilogue_plan) : wrd_label * option string :=
  let wide := gfw_rebind (drg_wide (dre_gemm plan)) in
  let reads := wrd_read_extents (dre_reads plan) in
  match wrdc_emit_module gfr_entry false wide false false false 0 None reads (Some (dre_recipe plan)) with
  | Some text => (WrdAsyncSyncProved, Some text)
  | None => (WrdLegacy, None)
  end.

(** ** 3. [direct_rne_epilogue] RS route *)

Definition drer_labelled_native (plan : drg_rs_epilogue_plan) : wrd_label * option string :=
  let tail := drer_tail plan in
  let wide := gfw_rebind (drg_wide (dre_gemm tail)) in
  let reads := wrd_read_extents (dre_reads tail) in
  match wrdc_emit_module drer_entry true wide false true (drer_swap plan) 0 None reads (Some (dre_recipe tail)) with
  | Some text => (WrdAsyncSyncProved, Some text)
  | None => (WrdLegacy, None)
  end.

(** ** 4. [direct_rne] / [direct_rne_epilogue] TN [split_k] partials route *)

Definition drg_tn_split_labelled_native (plan : drg_split_plan) : wrd_label * string :=
  let s := drgs_shape plan in
  let wide := gfw_rebind_output (drg_wide (drgs_base plan)) (tc_fast_z (gfr_split_words s)) in
  match wrdc_emit_module drg_tn_split_entry false wide false false false (gss_S s) None [] None with
  | Some text => (WrdAsyncSyncProved, text)
  | None => (WrdLegacy, "")
  end.

(** ** 5. [weight_stream_rne] RS streaming route *)

Definition drg_stream_gemm_labelled_native (plan : drg_stream_plan) : wrd_label * string :=
  let wide := gfw_rebind (drg_wide (drgm_base plan)) in
  let s := drgm_shape plan in
  match wrdc_emit_module drg_rs_entry true wide false true true 0 (Some (gst_OC s, gst_Qb s)) [] None with
  | Some text => (WrdAsyncSyncProved, text)
  | None => (WrdLegacy, "")
  end.

(** ** Soundness & legacy-retired theorems *)

Theorem drg_labelled_native_with_store_legacy : forall plan store out,
  drg_labelled_native_with_store plan store = (WrdLegacy, out) ->
  out = "".
Proof.
  intros plan store out H; unfold drg_labelled_native_with_store in H.
  destruct (wrdc_emit_module _ _ _ _ _ _ _ _ _ _); [discriminate | injection H as <-; reflexivity].
Qed.

Theorem drg_labelled_native_with_store_proved : forall plan store out,
  drg_labelled_native_with_store plan store = (WrdAsyncSyncProved, out) ->
  exists c,
    wrdc_cfg_of false (gfw_rebind (drg_wide plan)) store false false 0 None [] None = Some c /\
    wrdc_gateb c (wrd_kernel c) = true /\
    out = wrdc_module orp_gemm_entry (wrd_grid c) 1 (128 * wrd_n_cons c + wrd_prod_threads)%nat c (wrdc_body c (wrd_kernel c)) /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (wrd_rp c)) (wrd_trace c bo tc T C (wrd_kernel c)) /\
      thread_phased (pc_st0 (wrd_rp c)) (wrd_trace c bo tc T C (wrd_kernel c))).
Proof.
  intros plan store out H; unfold drg_labelled_native_with_store in H.
  destruct (wrdc_emit_module _ _ _ _ _ _ _ _ _ _) as [t|] eqn:E; [|discriminate].
  injection H as <-. exact (wrdc_emit_module_proved _ _ _ _ _ _ _ _ _ _ _ E).
Qed.

Theorem drg_rs_labelled_native_proved : forall plan out,
  drg_rs_labelled_native plan = (WrdAsyncSyncProved, Some out) ->
  exists c,
    wrdc_cfg_of true (gfw_rebind (drg_wide (drgr_base plan))) false true (drgr_swap plan) 0 None [] None = Some c /\
    wrdc_gateb c (wrd_kernel c) = true /\
    out = wrdc_module drg_rs_entry (wrd_grid c) 1 (128 * wrd_n_cons c + wrd_prod_threads)%nat c (wrdc_body c (wrd_kernel c)) /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (wrd_rp c)) (wrd_trace c bo tc T C (wrd_kernel c)) /\
      thread_phased (pc_st0 (wrd_rp c)) (wrd_trace c bo tc T C (wrd_kernel c))).
Proof.
  intros plan out H; unfold drg_rs_labelled_native in H.
  destruct (wrdc_emit_module _ _ _ _ _ _ _ _ _ _) as [t|] eqn:E; [|discriminate].
  injection H as <-. exact (wrdc_emit_module_proved _ _ _ _ _ _ _ _ _ _ _ E).
Qed.

Theorem dre_labelled_native_legacy : forall plan out,
  dre_labelled_native plan = (WrdLegacy, out) -> out = None.
Proof.
  intros plan out H; unfold dre_labelled_native in H.
  destruct (wrdc_emit_module _ _ _ _ _ _ _ _ _ _); [discriminate | injection H as <-; reflexivity].
Qed.

Theorem dre_labelled_native_proved : forall plan out,
  dre_labelled_native plan = (WrdAsyncSyncProved, Some out) ->
  exists c,
    wrdc_cfg_of false (gfw_rebind (drg_wide (dre_gemm plan))) false false false 0 None
      (wrd_read_extents (dre_reads plan)) (Some (dre_recipe plan)) = Some c /\
    wrdc_gateb c (wrd_kernel c) = true /\
    out = wrdc_module gfr_entry (wrd_grid c) 1 (128 * wrd_n_cons c + wrd_prod_threads)%nat c (wrdc_body c (wrd_kernel c)) /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (wrd_rp c)) (wrd_trace c bo tc T C (wrd_kernel c)) /\
      thread_phased (pc_st0 (wrd_rp c)) (wrd_trace c bo tc T C (wrd_kernel c))).
Proof.
  intros plan out H; unfold dre_labelled_native in H.
  destruct (wrdc_emit_module _ _ _ _ _ _ _ _ _ _) as [t|] eqn:E; [|discriminate].
  injection H as <-. exact (wrdc_emit_module_proved _ _ _ _ _ _ _ _ _ _ _ E).
Qed.

Theorem drer_labelled_native_legacy : forall plan out,
  drer_labelled_native plan = (WrdLegacy, out) -> out = None.
Proof.
  intros plan out H; unfold drer_labelled_native in H.
  destruct (wrdc_emit_module _ _ _ _ _ _ _ _ _ _); [discriminate | injection H as <-; reflexivity].
Qed.

Theorem drer_labelled_native_proved : forall plan out,
  drer_labelled_native plan = (WrdAsyncSyncProved, Some out) ->
  exists c,
    let tail := drer_tail plan in
    wrdc_cfg_of true (gfw_rebind (drg_wide (dre_gemm tail))) false true (drer_swap plan) 0 None
      (wrd_read_extents (dre_reads tail)) (Some (dre_recipe tail)) = Some c /\
    wrdc_gateb c (wrd_kernel c) = true /\
    out = wrdc_module drer_entry (wrd_grid c) 1 (128 * wrd_n_cons c + wrd_prod_threads)%nat c (wrdc_body c (wrd_kernel c)) /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (wrd_rp c)) (wrd_trace c bo tc T C (wrd_kernel c)) /\
      thread_phased (pc_st0 (wrd_rp c)) (wrd_trace c bo tc T C (wrd_kernel c))).
Proof.
  intros plan out H; unfold drer_labelled_native in H.
  destruct (wrdc_emit_module _ _ _ _ _ _ _ _ _ _) as [t|] eqn:E; [|discriminate].
  injection H as <-. exact (wrdc_emit_module_proved _ _ _ _ _ _ _ _ _ _ _ E).
Qed.

Theorem drg_tn_split_labelled_native_legacy : forall plan out,
  drg_tn_split_labelled_native plan = (WrdLegacy, out) -> out = "".
Proof.
  intros plan out H; unfold drg_tn_split_labelled_native in H.
  destruct (wrdc_emit_module _ _ _ _ _ _ _ _ _ _); [discriminate | injection H as <-; reflexivity].
Qed.

Theorem drg_tn_split_labelled_native_proved : forall plan out,
  drg_tn_split_labelled_native plan = (WrdAsyncSyncProved, out) ->
  exists c,
    let s := drgs_shape plan in
    wrdc_cfg_of false (gfw_rebind_output (drg_wide (drgs_base plan)) (tc_fast_z (gfr_split_words s)))
      false false false (gss_S s) None [] None = Some c /\
    wrdc_gateb c (wrd_kernel c) = true /\
    out = wrdc_module drg_tn_split_entry (wrd_grid c) (if Nat.eqb (gss_S s) 0 then 1%nat else gss_S s)
            (128 * wrd_n_cons c + wrd_prod_threads)%nat c (wrdc_body c (wrd_kernel c)) /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (wrd_rp c)) (wrd_trace c bo tc T C (wrd_kernel c)) /\
      thread_phased (pc_st0 (wrd_rp c)) (wrd_trace c bo tc T C (wrd_kernel c))).
Proof.
  intros plan out H; unfold drg_tn_split_labelled_native in H.
  destruct (wrdc_emit_module _ _ _ _ _ _ _ _ _ _) as [t|] eqn:E; [|discriminate].
  injection H as <-. exact (wrdc_emit_module_proved _ _ _ _ _ _ _ _ _ _ _ E).
Qed.

Theorem drg_stream_gemm_labelled_native_legacy : forall plan out,
  drg_stream_gemm_labelled_native plan = (WrdLegacy, out) -> out = "".
Proof.
  intros plan out H; unfold drg_stream_gemm_labelled_native in H.
  destruct (wrdc_emit_module _ _ _ _ _ _ _ _ _ _); [discriminate | injection H as <-; reflexivity].
Qed.

Theorem drg_stream_gemm_labelled_native_proved : forall plan out,
  drg_stream_gemm_labelled_native plan = (WrdAsyncSyncProved, out) ->
  exists c,
    let s := drgm_shape plan in
    wrdc_cfg_of true (gfw_rebind (drg_wide (drgm_base plan))) false true true 0
      (Some (gst_OC s, gst_Qb s)) [] None = Some c /\
    wrdc_gateb c (wrd_kernel c) = true /\
    out = wrdc_module drg_rs_entry (wrd_grid c) 1 (128 * wrd_n_cons c + wrd_prod_threads)%nat c (wrdc_body c (wrd_kernel c)) /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (wrd_rp c)) (wrd_trace c bo tc T C (wrd_kernel c)) /\
      thread_phased (pc_st0 (wrd_rp c)) (wrd_trace c bo tc T C (wrd_kernel c))).
Proof.
  intros plan out H; unfold drg_stream_gemm_labelled_native in H.
  destruct (wrdc_emit_module _ _ _ _ _ _ _ _ _ _) as [t|] eqn:E; [|discriminate].
  injection H as <-. exact (wrdc_emit_module_proved _ _ _ _ _ _ _ _ _ _ _ E).
Qed.

(** ** 6. Proved wide TMA-RNE GEMM launch wrapper for stable-row / ordered-row pipelines (#1706) *)

Definition orp_wide_labelled_native (plan : ww_print_plan) : wrd_label * option string :=
  let wide := gfw_rebind plan in
  match wrdc_emit_module orp_gemm_entry false wide false false false 0 None [] None with
  | Some text => (WrdAsyncSyncProved, Some text)
  | None => (WrdLegacy, None)
  end.

Theorem orp_wide_labelled_native_proved : forall plan out,
  orp_wide_labelled_native plan = (WrdAsyncSyncProved, Some out) ->
  exists c,
    wrdc_cfg_of false (gfw_rebind plan) false false false 0 None [] None = Some c /\
    wrdc_gateb c (wrd_kernel c) = true /\
    out = wrdc_module orp_gemm_entry (wrd_grid c) 1 (128 * wrd_n_cons c + wrd_prod_threads)%nat c (wrdc_body c (wrd_kernel c)) /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (wrd_rp c)) (wrd_trace c bo tc T C (wrd_kernel c)) /\
      thread_phased (pc_st0 (wrd_rp c)) (wrd_trace c bo tc T C (wrd_kernel c))).
Proof.
  intros plan out H; unfold orp_wide_labelled_native in H.
  destruct (wrdc_emit_module _ _ _ _ _ _ _ _ _ _) as [t|] eqn:E; [|discriminate].
  injection H as <-. exact (wrdc_emit_module_proved _ _ _ _ _ _ _ _ _ _ _ E).
Qed.

(** ** 7. Proved small-tile and batched TN direct-RNE GEMM wrapper (64x64, 64x128, 128x64) *)

Definition small_tn_labelled_native (plan : drg_plan) : wrd_label * option string :=
  let wide := gfw_rebind (drg_wide plan) in
  match wrdc_emit_module orp_small_entry false wide false false false 0 None [] None with
  | Some text => (WrdAsyncSyncProved, Some text)
  | None => (WrdLegacy, None)
  end.

Theorem small_tn_labelled_native_legacy : forall plan out,
  small_tn_labelled_native plan = (WrdLegacy, out) ->
  out = None.
Proof.
  intros plan out H; unfold small_tn_labelled_native in H.
  destruct (wrdc_emit_module _ _ _ _ _ _ _ _ _ _); [discriminate | injection H as <-; reflexivity].
Qed.

Theorem small_tn_labelled_native_proved : forall plan out,
  small_tn_labelled_native plan = (WrdAsyncSyncProved, Some out) ->
  exists c,
    wrdc_cfg_of false (gfw_rebind (drg_wide plan)) false false false 0 None [] None = Some c /\
    wrdc_gateb c (wrd_kernel c) = true /\
    out = wrdc_module orp_small_entry (wrd_grid c) 1 (128 * wrd_n_cons c + wrd_prod_threads)%nat c (wrdc_body c (wrd_kernel c)) /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (wrd_rp c)) (wrd_trace c bo tc T C (wrd_kernel c)) /\
      thread_phased (pc_st0 (wrd_rp c)) (wrd_trace c bo tc T C (wrd_kernel c))).
Proof.
  intros plan out H; unfold small_tn_labelled_native in H.
  destruct (wrdc_emit_module _ _ _ _ _ _ _ _ _ _) as [t|] eqn:E; [|discriminate].
  injection H as <-. exact (wrdc_emit_module_proved _ _ _ _ _ _ _ _ _ _ _ E).
Qed.
