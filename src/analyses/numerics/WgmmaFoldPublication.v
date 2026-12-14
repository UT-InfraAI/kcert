(** Connect the raw store operands to the existing direct and phase-route
    machines. The producer can run in any order. Its publication log is
    newest first; the fold visits the addresses in its own source order. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction
  WgmmaConvContraction WgmmaConvUnguarded WgmmaConvVolume.
From Kcert.Spec.target Require Import WgmmaTf32Numerics.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOutput.
From Kcert.Analyses.tf32conv Require Import Tf32ConvDischarge.
From Kcert.Analyses.numerics Require Import WgmmaConvPlanar WgmmaConvNumerics WgmmaConvPremised
  WgmmaPhaseConv WgmmaPhaseWord Tf32ConvPrerounded WgmmaFoldTrace WgmmaFoldOrders.
Open Scope nat_scope.

(** A physical 128-pixel tile is split between two 64-row consumers.
    Every active channel of a pixel is in the same consumer's registers,
    including when the tile straddles batches or ends in a partial row. *)
Theorem wfold_tile_operand : forall s g rows b p c value,
  tg_shape_validb s=true -> tg_out_d s=1 -> wc_linear g=true ->
  p<tg_out_plane s -> c<tg_out_channels s -> b*tg_out_channels s+c<rows ->
  let pixel := b*tg_out_plane s+p in
  let slot := pixel mod 128 in
  In (wfold_channel_site (tg_out_channels s) (tg_out_plane s) b p c,
      value (slot mod 64) c)
    (wc_unit_outputs s g rows (pixel/128) (slot/64) value).
Proof.
  intros s g rows b p c value Valid Depth Linear P C Active pixel slot.
  rewrite wcf_outputs_planar by assumption. unfold wcv_unit_outputs.
  apply in_flat_map. exists (slot mod 64). split.
  { apply in_seq. pose proof (Nat.mod_upper_bound slot 64 ltac:(lia)). lia. }
  apply in_flat_map. exists c. split; [apply in_seq; lia|].
  assert (Pixel : wc_slot_pixel (pixel/128) (64*(slot/64)+slot mod 64)=pixel).
  { unfold wc_slot_pixel. rewrite <- Nat.div_mod_eq. unfold slot. apply eq_sym, Nat.div_mod_eq. }
  rewrite Pixel. unfold wcv_batch,wcv_position,pixel.
  destruct (wpc_divmod b (tg_out_plane s) p P) as [Batch Pos].
  rewrite Batch, Pos, (proj2 (Nat.ltb_lt _ _) Active). left. reflexivity.
Qed.

(** A dense oracle may fill arbitrary words at untouched addresses.
    [extra] contains auxiliary reads, e.g. the shifted-moments anchor;
    each such read and each checked event must come from the producer. *)
Theorem wfold_guard_free_compose : forall native s g rows plan grid w x actions final,
  h100_wgmma_tf32_documented_conformance native -> tg_shape_validb s=true ->
  tc_words_valid w -> tc_words_valid x -> wcf_precondition true s rows w x ->
  wcf_run native s g rows plan grid w x actions wc_initial final ->
  forall A eqA (step : A -> wfold_event -> A) seed extra order y chunks carries out,
  wfold_check eqA step seed order y chunks carries out = true ->
  (forall i, In i extra -> In (i,y i) (wc_log final)) ->
  incl (concat chunks) (wc_log final) ->
  out = fold_left step (wfold_stream order y) seed /\
  forall i, In i (extra++order) ->
    wc_published_related wgmma_tf32_documented_parameters s w x rows i (y i).
Proof.
  intros native s g rows plan grid w x actions final Conform Shape WV XV Pre Run
    A eqA step seed extra order y chunks carries out Check Extra Covered.
  apply wfold_check_spec in Check as [Stream [_ Exact]]. split; [exact Exact|].
  intros i Member. eapply wc_initial_run_outputs_related_documented; try eassumption.
  - exact (wcx_run_guarded_below native true s g rows plan grid w x actions final WV XV Pre Run).
  - apply in_app_iff in Member as [M|M]; [apply Extra; exact M|].
    apply Covered. rewrite Stream. apply in_map_iff. exists i. auto.
Qed.

(** For a phase convolution, the consumer's logical word comes from the
    rounded phase workspace at the cropped physical position [p]. This
    supplies the last conjunct of [wpc_phase_word], hence its existing
    bound against the original transposed-convolution tensors. *)
Theorem wfold_phase_stage : forall s rows wk xn weights inputs b c p v,
  tg_shape_validb s=true -> c<tg_out_channels s -> p<tg_out_plane s ->
  tp_written (wcf_weight_words s) wk weights ->
  tp_written (wcf_input_words s rows) xn inputs ->
  wc_published_related wgmma_tf32_documented_parameters s weights inputs rows
    (tg_output_index s (b*tg_out_channels s+c) p) v ->
  wpc_rounded_stage s wk xn b c p v.
Proof.
  intros s rows wk xn weights inputs b c p v Shape C P W X [Active Rel].
  cbv zeta in Rel. unfold tg_output_index in Rel,Active.
  destruct (wpc_divmod (b*tg_out_channels s+c) (tg_out_plane s) p P) as [Row Pos].
  destruct (wpc_divmod b (tg_out_channels s) c C) as [Batch Channel].
  rewrite Row,Pos,Batch,Channel in Rel.
  assert (Live : b*tg_out_channels s+c<rows).
  { destruct (Nat.lt_ge_cases (b*tg_out_channels s+c) rows); [assumption|].
    pose proof (Nat.mul_le_mono_r _ _ (tg_out_plane s) H). lia. }
  exists weights,inputs,(tg_active_batches s rows).
  split; [exact Shape|]. split; [|auto].
  unfold tg_active_batches. apply Nat.lt_le_trans with (S b); [lia|].
  apply Nat.div_le_lower_bound; lia.
Qed.

Theorem wfold_phase_operand : forall ic oc h w kh kw ph pw oph opw wt x b c oh ow
    wk xn weights inputs rows v,
  let ah:=oh mod 2 in let aw:=ow mod 2 in
  let th:=wpc_taps kh ah ph in let tw:=wpc_taps kw aw pw in
  let s:=wpc_shape ic oc h w th tw in
  let pos:=(oh/2+wpc_offset ah ph)*(w+tw-1)+(ow/2+wpc_offset aw pw) in
  0<ic -> 0<h -> 0<w -> c<oc ->
  wpc_coversb h kh ph oph=true -> wpc_coversb w kw pw opw=true ->
  oh<wpc_out h kh ph oph -> ow<wpc_out w kw pw opw ->
  tg_shape_validb s=true -> th*(tw*ic)<=tg_term_limit ->
  tc_words_valid wk -> tc_words_valid xn -> tc_words_small wk -> tc_words_small xn ->
  (forall ih iw i, ih<h -> iw<w -> i<ic -> xn (((b*h+ih)*w+iw)*ic+i)=x (((b*ic+i)*h+ih)*w+iw)) ->
  (forall j k i, j<th -> k<tw -> i<ic ->
    wk (((c*th+j)*tw+k)*ic+i)=wt (((i*oc+c)*kh+wpc_tap kh ah ph j)*kw+wpc_tap kw aw pw k)) ->
  tp_written (wcf_weight_words s) wk weights -> tp_written (wcf_input_words s rows) xn inputs ->
  wc_published_related wgmma_tf32_documented_parameters s weights inputs rows
    (tg_output_index s (b*oc+c) pos) v ->
  wpc_phase_word ic oc h w kh kw ph pw oph opw wt x b c oh ow v.
Proof.
  intros ic oc h w kh kw ph pw oph opw wt x b c oh ow wk xn weights inputs rows v
    ah aw th tw s pos Ic H W C CH CW OH OW Shape Terms WV XV WS XS X K WW XX Rel.
  destruct (wpc_coversb_sound _ _ _ _ CH oh OH) as [Th Qh].
  destruct (wpc_coversb_sound _ _ _ _ CW ow OW) as [Tw Qw].
  fold ah th in Th,Qh. fold aw tw in Tw,Qw.
  assert (Inside : pos<tg_out_plane s).
  { unfold tg_out_plane. change (tg_out_d s) with 1.
    unfold pos,s. rewrite wpc_shape_out_h,wpc_shape_out_w by assumption. nia. }
  unfold wpc_phase_word. fold ah aw th tw s pos.
  do 8 (split; [assumption|]). exists wk,xn. do 6 (split; [assumption|]).
  eapply wfold_phase_stage; eassumption.
Qed.
