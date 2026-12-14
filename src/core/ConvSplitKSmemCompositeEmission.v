(** * Proved composite emission for [cta.norm/nhwc_bn_stats] and [cta.norm/krsc_pack] (KCert #1706 Wave 4) *)

From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.staged Require Import AsyncRingOneRole AsyncBarrierKernel
  WgmmaRnaDirectComposite ConvSplitKSmemComposite.
From Kcert.Emit Require Import NormalizedPrinter ConvSplitKSmemCompositePrinter.
From Kcert.Core Require Import NativeKernelModule WgmmaConvSplitK WgmmaWidePointwiseFusion
  WgmmaDirectRneGemm WgmmaDirectRneGemmRs.
Import ListNotations.
Open Scope string_scope.

Definition wbnc_arguments_sig (plan : wbn_plan) : list string :=
  let d := wbn_d plan in
  let c := wbn_c plan in
  [wcs_fp32_arg_z (normalized_ssa 0) (d * c)%Z;
   wcs_fp32_arg_z (normalized_ssa 1) c;
   wcs_fp32_arg_z (normalized_ssa 2) c;
   wcs_fp32_arg_z (normalized_ssa 3) c;
   wcs_fp32_arg_z (normalized_ssa 4) c;
   wcs_fp32_arg_z (normalized_ssa 5) c;
   normalized_ssa 6 ++ ": index"].

Definition wbnc_labelled_native (plan : wbn_plan) : wcsc_label * string :=
  match wbnc_try_body (wbn_d plan) (wbn_c plan) (wbn_blk plan)
          (wbn_inv_d_hex plan) (wbn_eps_hex plan) (wbn_mom_hex plan)
          (wbn_omm_hex plan) (wbn_bessel_hex plan) with
  | Some body =>
      (WcscAsyncSyncProved,
       wgn_native_module wbn_entry (wbnc_arguments_sig plan) (wbn_grid plan) (wbn_block plan) "" body)
  | None => (WcscLegacy, "")
  end.

Theorem wbnc_emit_proved : forall plan out,
  wbnc_labelled_native plan = (WcscAsyncSyncProved, out) ->
  let prog := wbnc_prog (wbn_d plan) (wbn_c plan) (wbn_blk plan)
                (wbn_inv_d_hex plan) (wbn_eps_hex plan) (wbn_mom_hex plan)
                (wbn_omm_hex plan) (wbn_bessel_hex plan) in
  out = wgn_native_module wbn_entry (wbnc_arguments_sig plan) (wbn_grid plan) (wbn_block plan) ""
          (wbnc_print_body (wbn_blk plan) prog) /\
  forall bo tc,
    bridge_safe (ring_st0g wbnc_slots (wbn_blk plan)) (solo (bk_trace (wbn_blk plan) bo tc prog)) /\
    thread_settled (bk_trace (wbn_blk plan) bo tc prog).
Proof.
  intros plan out H prog.
  unfold wbnc_labelled_native in H.
  destruct (wbnc_try_body (wbn_d plan) (wbn_c plan) (wbn_blk plan)
              (wbn_inv_d_hex plan) (wbn_eps_hex plan) (wbn_mom_hex plan)
              (wbn_omm_hex plan) (wbn_bessel_hex plan)) as [body|] eqn:Et; [|discriminate].
  injection H as <-.
  destruct (wbnc_try_body_proved _ _ _ _ _ _ _ _ body Et) as [Hb Hsync].
  fold prog in Hb, Hsync. subst body. split; [reflexivity | exact Hsync].
Qed.

Theorem wbnc_bind_emit_proved :
  forall target component d c blk inv_d_hex eps_hex mom_hex omm_hex bessel_hex plan out,
  wbn_bind target component d c blk inv_d_hex eps_hex mom_hex omm_hex bessel_hex = Some plan ->
  wbnc_labelled_native plan = (WcscAsyncSyncProved, out) ->
  let prog := wbnc_prog (wbn_d plan) (wbn_c plan) (wbn_blk plan)
                (wbn_inv_d_hex plan) (wbn_eps_hex plan) (wbn_mom_hex plan)
                (wbn_omm_hex plan) (wbn_bessel_hex plan) in
  out = wgn_native_module wbn_entry (wbnc_arguments_sig plan) (wbn_grid plan) (wbn_block plan) ""
          (wbnc_print_body (wbn_blk plan) prog) /\
  forall bo tc,
    bridge_safe (ring_st0g wbnc_slots (wbn_blk plan)) (solo (bk_trace (wbn_blk plan) bo tc prog)) /\
    thread_settled (bk_trace (wbn_blk plan) bo tc prog).
Proof.
  intros target component d c blk inv_d_hex eps_hex mom_hex omm_hex bessel_hex plan out _ H.
  exact (wbnc_emit_proved plan out H).
Qed.

Definition wkrscc_arguments_sig (plan : wkrsc_plan) : list string :=
  let total := (Z.of_nat (wkrsc_oc plan) * Z.of_nat (wkrsc_ic plan) * Z.of_nat (wkrsc_taps plan))%Z in
  [wcs_fp32_arg_z (normalized_ssa 0) total;
   wcs_fp32_arg_z (normalized_ssa 1) total].

Definition wkrscc_labelled_native (plan : wkrsc_plan) : wcsc_label * string :=
  match wkrscc_try_body (wkrsc_oc plan) (wkrsc_ic plan) (wkrsc_taps plan) with
  | Some body =>
      (WcscAsyncSyncProved,
       wgn_native_module wkrsc_entry (wkrscc_arguments_sig plan) (wkrsc_grid plan) wkrsc_block "" body)
  | None => (WcscLegacy, "")
  end.

Theorem wkrscc_emit_proved : forall plan out,
  wkrscc_labelled_native plan = (WcscAsyncSyncProved, out) ->
  let prog := wkrscc_prog (wkrsc_oc plan) (wkrsc_ic plan) (wkrsc_taps plan) in
  out = wgn_native_module wkrsc_entry (wkrscc_arguments_sig plan) (wkrsc_grid plan) wkrsc_block ""
          (wkrscc_print_body (wkrsc_taps plan) prog) /\
  forall bo tc,
    bridge_safe (ring_st0g wkrscc_slots wkrscc_workers) (solo (bk_trace wkrscc_workers bo tc prog)) /\
    thread_settled (bk_trace wkrscc_workers bo tc prog).
Proof.
  intros plan out H prog.
  unfold wkrscc_labelled_native in H.
  destruct (wkrscc_try_body (wkrsc_oc plan) (wkrsc_ic plan) (wkrsc_taps plan)) as [body|] eqn:Et; [|discriminate].
  injection H as <-.
  destruct (wkrscc_try_body_proved _ _ _ body Et) as [Hb Hsync].
  fold prog in Hb, Hsync. subst body. split; [reflexivity | exact Hsync].
Qed.

Theorem wkrscc_bind_emit_proved : forall target component oc ic taps plan out,
  wkrsc_bind target component oc ic taps = Some plan ->
  wkrscc_labelled_native plan = (WcscAsyncSyncProved, out) ->
  let prog := wkrscc_prog (wkrsc_oc plan) (wkrsc_ic plan) (wkrsc_taps plan) in
  out = wgn_native_module wkrsc_entry (wkrscc_arguments_sig plan) (wkrsc_grid plan) wkrsc_block ""
          (wkrscc_print_body (wkrsc_taps plan) prog) /\
  forall bo tc,
    bridge_safe (ring_st0g wkrscc_slots wkrscc_workers) (solo (bk_trace wkrscc_workers bo tc prog)) /\
    thread_settled (bk_trace wkrscc_workers bo tc prog).
Proof.
  intros target component oc ic taps plan out _ H.
  exact (wkrscc_emit_proved plan out H).
Qed.

(** ** 3. Zero-SMEM split-K ordered FP32 4-wide reduction ([wcs_reduce], [drg_split_reduce], [dre_split_reduce]) *)

Definition wcs_reduce_arguments_sig (plan : wcs_plan) : list string :=
  [wcs_fp32_arg_z (normalized_ssa 0) (tc_fast_z (wcs_splits plan) * wcs_cap plan)%Z;
   wcs_fp32_arg_z (normalized_ssa 1) (wcs_cap plan);
   normalized_ssa 2 ++ ": index"].

Definition wcs_reduce_labelled_native (plan : wcs_plan) : wcsc_label * string :=
  match wcsrc_try_body (wcs_cap plan) (wcs_splits plan) 0 [] None with
  | Some body =>
      (WcscAsyncSyncProved,
       wgn_native_module wcs_reduce_entry (wcs_reduce_arguments_sig plan) (wcs_reduce_grid plan) 256 "" body)
  | None => (WcscLegacy, wcs_reduce_native plan)
  end.

Theorem wcs_reduce_emit_proved : forall plan out,
  wcs_reduce_labelled_native plan = (WcscAsyncSyncProved, out) ->
  exists breads epi,
    let prog := wcsrc_prog (wcs_cap plan) (wcs_splits plan) 0 breads epi in
    out = wgn_native_module wcs_reduce_entry (wcs_reduce_arguments_sig plan) (wcs_reduce_grid plan) 256 ""
            (wcsrc_print_body prog) /\
    forall bo tc,
      bridge_safe (ring_st0g wcsrc_slots wcsrc_workers) (solo (bk_trace wcsrc_workers bo tc prog)) /\
      thread_settled (bk_trace wcsrc_workers bo tc prog).
Proof.
  intros plan out H. unfold wcs_reduce_labelled_native in H.
  destruct (wcsrc_try_body _ _ _ _ _) as [body|] eqn:Et; [|discriminate].
  injection H as <-.
  destruct (wcsrc_try_body_proved _ _ _ _ _ _ Et) as (breads & epi & Hb & Hsync).
  exists breads, epi. subst body. split; [reflexivity | exact Hsync].
Qed.

Definition drg_split_reduce_arguments_sig (plan : drg_split_plan) : list string :=
  let s := drgs_shape plan in
  [wcs_fp32_arg_z (normalized_ssa 0) (tc_fast_z (gfr_split_words s));
   wcs_fp32_arg_z (normalized_ssa 1) (tc_fast_z (gss_M s * gss_N s));
   normalized_ssa 2 ++ ": index"].

Definition drg_split_reduce_labelled_native (plan : drg_split_plan) : wcsc_label * string :=
  let s := drgs_shape plan in
  match wcsrc_try_body (tc_fast_z (gss_M s * gss_N s)) (gss_S s) 0 [] None with
  | Some body =>
      (WcscAsyncSyncProved,
       wgn_native_module drg_split_reduce_entry (drg_split_reduce_arguments_sig plan)
         (drg_split_reduce_grid plan) 256 "" body)
  | None => (WcscLegacy, drg_split_reduce_native plan)
  end.

Theorem drg_split_reduce_emit_proved : forall plan out,
  drg_split_reduce_labelled_native plan = (WcscAsyncSyncProved, out) ->
  exists breads epi,
    let s := drgs_shape plan in
    let prog := wcsrc_prog (tc_fast_z (gss_M s * gss_N s)) (gss_S s) 0 breads epi in
    out = wgn_native_module drg_split_reduce_entry (drg_split_reduce_arguments_sig plan)
            (drg_split_reduce_grid plan) 256 "" (wcsrc_print_body prog) /\
    forall bo tc,
      bridge_safe (ring_st0g wcsrc_slots wcsrc_workers) (solo (bk_trace wcsrc_workers bo tc prog)) /\
      thread_settled (bk_trace wcsrc_workers bo tc prog).
Proof.
  intros plan out H. unfold drg_split_reduce_labelled_native in H.
  destruct (wcsrc_try_body _ _ _ _ _) as [body|] eqn:Et; [|discriminate].
  injection H as <-.
  destruct (wcsrc_try_body_proved _ _ _ _ _ _ Et) as (breads & epi & Hb & Hsync).
  exists breads, epi. subst body. split; [reflexivity | exact Hsync].
Qed.

Definition dre_split_reduce_arguments_sig (ep : drg_epilogue_plan) (plan : drg_split_plan) : list string :=
  drg_split_reduce_arguments_sig plan ++
  map (fun '(view, p) => normalized_ssa p ++ ": " ++ gfw_view_type view)
      (combine (dre_reads ep) (seq 3 (List.length (dre_reads ep)))).

Definition dre_split_reduce_labelled_native (ep : drg_epilogue_plan) (plan : drg_split_plan)
    : wcsc_label * option string :=
  let s := drgs_shape plan in
  let reads := map (fun v => (gfw_view_id v, tc_fast_z (gfw_view_words v))) (dre_reads ep) in
  match wcsrc_try_body (tc_fast_z (gss_M s * gss_N s)) (gss_S s) (gss_N s) reads (Some (dre_recipe ep)) with
  | Some body =>
      (WcscAsyncSyncProved,
       Some (wgn_native_module drg_split_reduce_entry (dre_split_reduce_arguments_sig ep plan)
               (drg_split_reduce_grid plan) 256 "" body))
  | None => (WcscLegacy, dre_split_reduce_native ep plan)
  end.

Theorem dre_split_reduce_emit_proved : forall ep plan out,
  dre_split_reduce_labelled_native ep plan = (WcscAsyncSyncProved, Some out) ->
  exists breads epi,
    let s := drgs_shape plan in
    let prog := wcsrc_prog (tc_fast_z (gss_M s * gss_N s)) (gss_S s) (gss_N s) breads epi in
    out = wgn_native_module drg_split_reduce_entry (dre_split_reduce_arguments_sig ep plan)
            (drg_split_reduce_grid plan) 256 "" (wcsrc_print_body prog) /\
    forall bo tc,
      bridge_safe (ring_st0g wcsrc_slots wcsrc_workers) (solo (bk_trace wcsrc_workers bo tc prog)) /\
      thread_settled (bk_trace wcsrc_workers bo tc prog).
Proof.
  intros ep plan out H. unfold dre_split_reduce_labelled_native in H.
  destruct (wcsrc_try_body _ _ _ _ _) as [body|] eqn:Et; [|discriminate].
  injection H as <-.
  destruct (wcsrc_try_body_proved _ _ _ _ _ _ Et) as (breads & epi & Hb & Hsync).
  exists breads, epi. subst body. split; [reflexivity | exact Hsync].
Qed.

(** ** 4. Zero-SMEM stem NCHW -> [B*OH*OW, k_pad] im2col ([cta.norm/stem_im2col]) *)

Definition wstemc_arguments_sig (plan : wstem_plan) : list string :=
  let in_tot := (tc_fast_z (wstem_b plan) * tc_fast_z (wstem_ic plan) *
                 tc_fast_z (wstem_h plan) * tc_fast_z (wstem_w plan))%Z in
  let col_tot := (tc_fast_z (wstem_b plan) * tc_fast_z (wstem_oh plan) *
                  tc_fast_z (wstem_ow plan) * tc_fast_z (wstem_kpad plan))%Z in
  [wcs_fp32_arg_z (normalized_ssa 0) in_tot;
   wcs_fp32_arg_z (normalized_ssa 1) col_tot;
   normalized_ssa 2 ++ ": index"].

Definition wstemc_labelled_native (plan : wstem_plan) : wcsc_label * string :=
  match wstemc_try_body (wstem_b plan) (wstem_ic plan) (wstem_h plan) (wstem_w plan)
          (wstem_oh plan) (wstem_ow plan) (wstem_kh plan) (wstem_kw plan)
          (wstem_sh plan) (wstem_sw plan) (wstem_ph plan) (wstem_pw plan) (wstem_kpad plan) with
  | Some body =>
      (WcscAsyncSyncProved,
       wgn_native_module wstem_entry (wstemc_arguments_sig plan) (wstem_grid plan) (wstem_block plan) "" body)
  | None => (WcscLegacy, wstem_native plan)
  end.

Theorem wstemc_emit_proved : forall plan out,
  wstemc_labelled_native plan = (WcscAsyncSyncProved, out) ->
  let prog := wstemc_prog (wstem_b plan) (wstem_ic plan) (wstem_h plan) (wstem_w plan)
                (wstem_oh plan) (wstem_ow plan) (wstem_kh plan) (wstem_kw plan)
                (wstem_sh plan) (wstem_sw plan) (wstem_ph plan) (wstem_pw plan) (wstem_kpad plan) in
  out = wgn_native_module wstem_entry (wstemc_arguments_sig plan) (wstem_grid plan) (wstem_block plan) ""
          (wstemc_print_body prog) /\
  forall bo tc,
    bridge_safe (ring_st0g wstemc_slots (wstem_kpad plan)) (solo (bk_trace (wstem_kpad plan) bo tc prog)) /\
    thread_settled (bk_trace (wstem_kpad plan) bo tc prog).
Proof.
  intros plan out H. unfold wstemc_labelled_native in H.
  destruct (wstemc_try_body _ _ _ _ _ _ _ _ _ _ _ _ _) as [body|] eqn:Et; [|discriminate].
  injection H as <-.
  destruct (wstemc_try_body_proved _ _ _ _ _ _ _ _ _ _ _ _ _ _ Et) as [Hb Hsync].
  subst body. split; [reflexivity | exact Hsync].
Qed.

(** ** 5. Zero-SMEM streaming 1x1 weight pad ([stream_pad_weight]) *)

Definition wspadc_arguments_sig (plan : drg_stream_plan) : list string :=
  let s := drgm_shape plan in
  [wcs_fp32_arg_z (normalized_ssa 0) (tc_fast_z (gst_OC s * gst_K s));
   wcs_fp32_arg_z (normalized_ssa 1) (tc_fast_z (gfr_stream_words s))].

Definition wspadc_labelled_native (plan : drg_stream_plan) : wcsc_label * string :=
  let s := drgm_shape plan in
  match wspadc_try_body (gst_OC s) (gst_K s) (gst_Qb s) (gst_Kp s) with
  | Some body =>
      (WcscAsyncSyncProved,
       wgn_native_module drg_stream_pad_entry (wspadc_arguments_sig plan) (drg_stream_pad_grid plan) 256 "" body)
  | None => (WcscLegacy, drg_stream_pad_native plan)
  end.

Theorem wspadc_emit_proved : forall plan out,
  wspadc_labelled_native plan = (WcscAsyncSyncProved, out) ->
  let s := drgm_shape plan in
  let prog := wspadc_prog (gst_OC s) (gst_K s) (gst_Qb s) (gst_Kp s) in
  out = wgn_native_module drg_stream_pad_entry (wspadc_arguments_sig plan) (drg_stream_pad_grid plan) 256 ""
          (wspadc_print_body prog) /\
  forall bo tc,
    bridge_safe (ring_st0g wspadc_slots wspadc_workers) (solo (bk_trace wspadc_workers bo tc prog)) /\
    thread_settled (bk_trace wspadc_workers bo tc prog).
Proof.
  intros plan out H. unfold wspadc_labelled_native in H.
  destruct (wspadc_try_body _ _ _ _) as [body|] eqn:Et; [|discriminate].
  injection H as <-.
  destruct (wspadc_try_body_proved _ _ _ _ _ Et) as [Hb Hsync].
  subst body. split; [reflexivity | exact Hsync].
Qed.
