(** Instantiate the output cover on the printer's geometry choices and the
    pipeline's actual memory logs. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.machine Require Import Tf32ConvContraction WgmmaTf32Contraction
  WgmmaPresplitContraction WgmmaConvContraction WgmmaConvVolume.
From Kcert.Analyses.wgmma Require Import WgmmaConvPlan WgmmaConvPhaseLayout WgmmaPresplitPlan
  WgmmaFinishedCover WgmmaConvFinishedCover.
From Kcert.Analyses.tf32conv Require Import WgmmaPhaseStoreRecipe WgmmaConvFoldRecipe Tf32ConvRecipe Tf32ConvEpilogueTemplate.
From Kcert.Analyses.warpfold Require Import WarpFoldLaunch.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
From Kcert.Emit Require Import WgmmaConvFoldPlan WgmmaPhaseStorePrinter WgmmaConvEpiloguePrinter
 WgmmaPresplitEpiloguePrinter.
From Kcert.Analyses.numerics Require Import WgmmaConvPremised.
From Kcert.Emit Require Import WgmmaConvPrinter WgmmaPresplitGemmPrinter.
From Kcert.Numerics.output Require Import Tf32PipelineStage WgmmaStoreCover WgmmaPrinterFacts.
Import ListNotations.
Open Scope nat_scope.

(** The generic [wc] stage dispatches on volume first and the planar guard
    second. Derive both geometry and grid facts from successful selection. *)
Theorem wc_selected_finished_covers origin bits flags sites fn plan native rows base w x actions final :
  wc_native_plan_of origin bits flags sites fn=Some plan ->
  let s:=wcp_shape plan in let g:=wcp_geometry plan in let grid:=wcp_grid plan in
  wcy_run native plan s g rows (wc_plan s grid base) grid w x actions final ->
  wc_schedule_exhausted (if wc3_volumeb s then wcv_tiles s rows else wc_tiles s g rows) grid final ->
  forall r p,r<rows -> p<tg_out_plane s -> exists raw,In (tg_output_index s r p,raw) (wc_log final).
Proof.
  intros Selected s g grid Run Ended.
  destruct (wc_native_plan_requires_recipe _ _ _ _ _ _ Selected)
    as [orig [recipe [_ [_ [_ [_ [_ [_ [Printed [Shape [Geom [_ [block [launch [xe [we [oe [be [Dims [Block [G [Grid Rest]]]]]]]]]]]]]]]]]]]]]].
  fold s in Shape;rewrite <-Shape in Printed,Geom,Grid.
  assert (GridPos:0<grid) by
    (unfold grid;rewrite Grid;apply wc_print_grid_positive;lia).
  pose proof (wc_printed_channels _ Printed) as OC.
  unfold wcy_run in Run. destruct (wc3_volumeb s) eqn:Vol.
  - exact (wc_volume_finished_covers _ _ _ _ _ _ _ _ _ GridPos OC Run Ended).
  - assert (Geo:wc_geometry_validb g=true) by (unfold g;rewrite Geom;apply wc_selected_geometry_valid).
    exact (wc_planar_finished_covers _ _ _ _ _ _ _ _ _ _ _ Geo (wc_printed_plane _ Printed Vol) GridPos OC Run Ended).
Qed.

(** Shared by the scalar convolution and GEMM epilogues. *)
Lemma wce_epilogue_log_covers tail log i :
  (exists raw,In (i,raw) log) -> exists word,In (i,word) (wce_log tail log).
Proof.
  intros [raw I];exists (tail i raw);apply in_map_iff;exists (i,raw);auto.
Qed.

Theorem wpe_finished_covers native fast gs rows kact grid base xa xb actions final tail :
  0<grid -> let s:=wpl_shape gs rows kact in
  wpm_brun native fast s (wpl_plan s grid base) grid xa xb actions wg_initial final ->
  wp_schedule_exhausted s grid final -> forall r c,r<rows -> c<wg_cols s ->
    exists word,In (wg_output_index s r c,word) (wce_log tail (wg_log final)).
Proof.
  intros G s Run Done r c R C;apply wce_epilogue_log_covers.
  exact (wp_presplit_finished_covers _ _ _ _ _ _ _ _ _ _ _ G Run Done r c R C).
Qed.

Theorem wce_finished_covers native free s rows base grid w x acts final tail :
  wc_shape_gateb s=true -> 0<grid -> let g:=wc_select_geometry s in
  wcx_run native free s g rows (wc_plan s grid base) grid w x acts final ->
  wc_schedule_exhausted (wc_tiles s g rows) grid final ->
  forall r p,r<rows -> p<tg_out_plane s ->
    exists word,In (tg_output_index s r p,word) (wce_log tail (wc_log final)).
Proof.
  intros Gate G g Run Done r p R P.
  assert (Printed:wc_printedb s=true) by (unfold wc_printedb;rewrite Gate;reflexivity).
  assert (D:tg_depth s=1) by (unfold wc_shape_gateb in Gate;apply Nat.eqb_eq;repeat rewrite andb_true_iff in Gate;tauto).
  apply wce_epilogue_log_covers.
  eapply wc_planar_finished_covers;[apply wc_selected_geometry_valid|apply wc_printed_plane;
    [exact Printed|apply wc3_volume_planar;exact D]|exact G|apply wc_printed_channels;exact Printed|exact Run|exact Done|exact R|exact P].
Qed.

(** Both store forms: every word of the stage's parity class (one H parity and, for a phase store, one W
    parity) is written by a finished run. *)
Theorem wci_finished_covers native free s g rows plan grid w x acts final m tail :
  wc_geometry_validb g=true -> tg_out_plane s=tg_out_h s*tg_out_w s -> 0<grid -> 0<tg_out_channels s ->
  wcx_run native free s g rows plan grid w x acts final -> wc_schedule_exhausted (wc_tiles s g rows) grid final ->
  wci_map_validb s m=true -> wci_stage_covered m rows (wci_memory_log s m tail (wc_log final)).
Proof.
  intros Geo Plane G OC Run Done V.
  exact (wci_memory_complete s m rows tail _ V (wc_planar_finished_covers _ _ _ _ _ _ _ _ _ _ _ Geo Plane G OC Run Done)).
Qed.
