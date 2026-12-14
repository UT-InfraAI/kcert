(** Connect a tail load to the log of its volumetric producer. The read
    premise names the actual word at its cropped, pitched address. A partial
    producer run can justify only the sites it published. *)
From Stdlib Require Import Lists.List ZArith Lia.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction WgmmaConvContraction WgmmaConvVolume.
From Kcert.Spec.target Require Import WgmmaTf32Numerics.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOutput.
From Kcert.Analyses.tf32conv Require Import Tf32ConvShape Tf32ConvDischarge.
From Kcert.Analyses.numerics Require Import Tf32ConvPrerounded WgmmaConvRange WgmmaConvNumerics
  WgmmaConvVolumeNumerics WgmmaPhaseConv WgmmaPhaseWord WgmmaVolumeWord PhaseTailLayout.
Open Scope nat_scope.

Definition pt_stored s := pt_coords (tg_out_d s) (tg_out_h s) (tg_out_w s).
Definition pt_output d h w := pt_coords (wp3_output d) (wp3_output h) (wp3_output w).
Definition pt_axis_offset a := wpc_offset (wp3_parity a) (wp3_pad a).
Definition pt_offset d h w := pt_coords (pt_axis_offset d) (pt_axis_offset h) (pt_axis_offset w).

Lemma pt_stage_geometry : forall ic oc d h w ext,
  let s:=wp3_stage_shape ic oc d h w ext in tg_shape_validb s=true ->
  0<ic /\ 0<wp3_extent h /\ 0<wp3_t h /\ 0<wp3_extent w /\ 0<wp3_stored_width w ext /\
  pt_stored s=pt_coords (wp3_extent d+wp3_t d-1) (wp3_extent h+wp3_t h-1)
    (wp3_extent w+wp3_stored_width w ext-1).
Proof.
  intros ic oc d h w ext s Shape. apply tg_shape_validb_facts in Shape.
  pose proof (tgs_d _ Shape) as D. pose proof (tgs_h _ Shape) as H. pose proof (tgs_w _ Shape) as W.
  pose proof (tg_axis_extent_positive _ _ _ _ _ D) as Ed.
  pose proof (tg_axis_extent_positive _ _ _ _ _ H) as Eh.
  pose proof (tg_axis_extent_positive _ _ _ _ _ W) as Ew.
  pose proof (tgx_kernel _ _ _ _ _ D) as Td. pose proof (tgx_kernel _ _ _ _ _ H) as Th.
  pose proof (tgx_kernel _ _ _ _ _ W) as Tw. pose proof (tgx_stride _ _ _ _ _ W) as Ic.
  change (0<wp3_extent w*ic) in Ew. change (0<wp3_stored_width w ext*ic) in Tw.
  change (0<ic) in Ic. assert (Wpos:0<wp3_extent w) by nia.
  assert (Twpos:0<wp3_stored_width w ext) by nia.
  repeat split; try assumption. unfold pt_stored. f_equal.
  - apply (wpc_shape_out_h ic oc (wp3_extent d) (wp3_extent w) (wp3_t d) (wp3_stored_width w ext)); assumption.
  - apply (wpc_shape_out_h ic oc (wp3_extent h) (wp3_extent w) (wp3_t h) (wp3_stored_width w ext)); assumption.
  - apply (wpc_shape_out_w ic oc (wp3_extent h) (wp3_extent w) (wp3_t h) (wp3_stored_width w ext)); assumption.
Qed.

Lemma pt_stage_address : forall ic oc d h w ext row,
  let s:=wp3_stage_shape ic oc d h w ext in
  0<ic -> 0<wp3_extent h -> 0<wp3_t h -> 0<wp3_extent w -> 0<wp3_stored_width w ext ->
  pt_address (pt_stored s) (pt_offset d h w) row (pt_half (pt_output d h w)) =
  tg_output_index s row (wp3_stage_pos h w d ext).
Proof.
  intros ic oc d h w ext row s Ic H Th W Tw.
  assert (Height:tg_out_h s=wp3_extent h+wp3_t h-1).
  { apply (wpc_shape_out_h ic oc (wp3_extent h) (wp3_extent w) (wp3_t h) (wp3_stored_width w ext)); assumption. }
  assert (Width:tg_out_w s=wp3_extent w+wp3_stored_width w ext-1).
  { apply (wpc_shape_out_w ic oc (wp3_extent h) (wp3_extent w) (wp3_t h) (wp3_stored_width w ext)); assumption. }
  unfold pt_address,tg_output_index. f_equal.
  unfold pt_pack,pt_stored,pt_pair,pt_offset,pt_half,pt_output,wp3_stage_pos,wp3_pos.
  cbv beta iota delta [pt_d pt_h pt_w]. now rewrite Height,Width.
Qed.

(** The documented machine discharges the budget in wpc_rounded_stage.
    The bounded operand hypotheses are exactly the #963/#972 interface.
    For #38, xn is the prepared pooled input. *)
Theorem pt_published_stage : forall native s rows plan grid wk xn weights inputs actions final b o pos v,
  h100_wgmma_tf32_documented_conformance native -> tg_shape_validb s=true ->
  tc_words_valid weights -> tc_words_valid inputs ->
  wcf_words_below (wcf_weight_words s) weights -> wcf_words_below (wcf_input_words s rows) inputs ->
  tp_written (wcf_weight_words s) wk weights -> tp_written (wcf_input_words s rows) xn inputs ->
  wcv_run native s rows plan grid weights inputs actions wc_initial final ->
  o<tg_out_channels s -> pos<tg_out_plane s ->
  In (tg_output_index s (b*tg_out_channels s+o) pos,v) (wc_log final) ->
  wpc_rounded_stage s wk xn b o pos v.
Proof.
  intros native s rows plan grid wk xn weights inputs actions final b o pos v
    Conform Shape WV XV W X Weights Inputs Run O P Member.
  destruct (wcv_initial_run_outputs_related_documented native s rows plan grid weights inputs actions final
    Conform Shape WV XV W X Run _ _ Member) as [Active Rel].
  unfold tg_output_index in Active,Rel. cbv zeta in Rel.
  destruct (pt_divmod (b*tg_out_channels s+o) (tg_out_plane s) pos P) as [Row Pos].
  destruct (pt_divmod b (tg_out_channels s) o O) as [Batch Channel].
  rewrite Row,Pos,Batch,Channel in Rel.
  assert (Live:b*tg_out_channels s+o<rows).
  { destruct (Nat.lt_ge_cases (b*tg_out_channels s+o) rows); [assumption|].
    pose proof (Nat.mul_le_mono_r _ _ (tg_out_plane s) H). lia. }
  assert (B:b<tg_active_batches s rows).
  { unfold tg_active_batches. assert (S b <= (rows+tg_out_channels s-1)/tg_out_channels s).
    { apply Nat.div_le_lower_bound; lia. } lia. }
  exists weights,inputs,(tg_active_batches s rows). repeat split; assumption.
Qed.

(** Instantiate the package's per-word phase relation from the selected
    physical read. Geometry and the original tensor views are supplied by
    the caller, and the machine supplies the rounded convolution result. *)
Theorem pt_phase_word_from_run : forall ic oc d h w b o ext wt x wk xn weights inputs
    native rows plan grid actions final v,
  let s:=wp3_stage_shape ic oc d h w ext in
  let site:=pt_half (pt_output d h w) in
  let offset:=pt_offset d h w in
  (ext=true -> wp3_t w=1) ->
  tc_words_valid wk -> tc_words_valid xn -> tc_words_small wk -> tc_words_small xn ->
  wp3_views ic oc d h w b o ext wt x wk xn ->
  h100_wgmma_tf32_documented_conformance native -> tg_shape_validb s=true ->
  tc_words_valid weights -> tc_words_valid inputs ->
  wcf_words_below (wcf_weight_words s) weights -> wcf_words_below (wcf_input_words s rows) inputs ->
  tp_written (wcf_weight_words s) wk weights -> tp_written (wcf_input_words s rows) xn inputs ->
  wcv_run native s rows plan grid weights inputs actions wc_initial final ->
  o<oc -> pt_inside (pt_stored s) (pt_pair Nat.add site offset) ->
  In (pt_address (pt_stored s) offset (b*oc+o) site,v) (wc_log final) ->
  wp3_phase_word ic oc d h w b o ext wt x v.
Proof.
  intros ic oc d h w b o ext wt x wk xn weights inputs native rows plan grid actions final v s site offset
    Ext WV XV WS XS Views Conform Shape Wv Xv Wb Xb WW XX Run O Inside Member.
  destruct (pt_stage_geometry _ _ _ _ _ _ Shape) as (Ic & H & Th & W & Tw & Size).
  pose proof (tgs_terms _ (tg_shape_validb_facts _ Shape)) as Terms.
  fold s in Size. pose proof Inside as Bounds. rewrite Size in Bounds. destruct Bounds as [Dq [Hq Wq]].
  unfold wp3_phase_word. fold s. split; [exact Ext|].
  split; [exact H|]. split; [exact W|]. split; [exact Tw|]. split; [exact Hq|].
  split; [exact Wq|]. split; [exact Dq|]. split; [exact Terms|].
  exists wk,xn. split; [exact WV|]. split; [exact XV|]. split; [exact WS|].
  split; [exact XS|]. split; [exact Views|].
  pose proof (pt_stage_address ic oc d h w ext (b*oc+o) Ic H Th W Tw) as Address.
  fold s site offset in Address. rewrite Address in Member.
  apply (pt_published_stage native s rows plan grid wk xn weights inputs actions final b o);
    try assumption.
  pose proof (pt_stage_address ic oc d h w ext 0 Ic H Th W Tw) as AtZero.
  fold s site offset in AtZero. change (pt_pack (pt_stored s) (pt_pair Nat.add site offset)=wp3_stage_pos h w d ext) in AtZero.
  rewrite <-AtZero. exact (pt_pack_bound _ _ Inside).
Qed.
