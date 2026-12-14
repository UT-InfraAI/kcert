(** The compact phase uses the existing persistent warpgroup schedule.
    Its worklist contains the live input-sized plane and its publication
    map puts channels adjacent within each position. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction WgmmaTf32Contraction
  WgmmaConvContraction WgmmaConvVolume.
From Kcert.Spec.target Require Import Tf32Numerics WgmmaTf32Numerics TmaIm2col5.
From Kcert.Analyses.tf32mma Require Import Tf32MmaChain Tf32MmaOutput.
From Kcert.Analyses.numerics Require Import WgmmaVolumeWord Tf32MmaNumerics Tf32ConvNumerics WgmmaConvNumerics WgmmaConvRange PhaseTailLayout.
From Kcert.Analyses.wgmma Require Import WgmmaConvFinishedCover WgmmaConvSchedule WgmmaConvPlan.
From Kcert.Numerics.output Require Import WgmmaStoreCover WgmmaConvResponseRuns.
From Kcert.Policies.kernelbench_l2_49 Require Import CompactNativeBudget CompactIm2col CompactOperand.
Import ListNotations.
Local Open Scope nat_scope.

Definition l49_live_shape := wp3_shape 32 64 16 32 32 1 1 1.
Definition l49_phase_size := tg_out_plane l49_live_shape.
Definition l49_phase_index batch position channel := (batch*l49_phase_size+position)*64+channel.
Definition l49_phase_reorder idx :=
  let row:=idx/l49_phase_size in l49_phase_index (row/64) (idx mod l49_phase_size) (row mod 64).
Definition l49_compact_tiles rows := wcv_tiles l49_live_shape rows.
Definition l49_compact_outputs rows t half value :=
  map (fun '(idx,v)=>(l49_phase_reorder idx,v)) (wcv_unit_outputs l49_live_shape rows t half value).

Definition l49_compact_staged shape padded rows plan weights inputs t half image_a image_b : Prop :=
  forall row channel step k,
    let p:=wc_slot_pixel t (64*half+row) in
    let batch:=p/l49_phase_size in let position:=p mod l49_phase_size in
    let unit:=wc_unit_plan plan (wc_unit_tile t half) in
    row<64 -> channel<64 -> batch*64+channel<rows -> step<tg_steps shape -> k<8 ->
    image_a step (wg_k_address (wg_plan_a unit 0 step) row k)=wcv_raw shape inputs batch (padded position) (8*step+k) /\
    image_b step (wg_k_address (wg_plan_b unit 0 step) channel k)=
      wc_unit_b shape weights (wg_index (wc_unit_shape shape) channel (8*step+k)).

Definition l49_compact_values native shape rows plan t half image_a image_b value : Prop :=
  forall row channel,
    row<64 -> channel<64 -> (wc_slot_pixel t (64*half+row)/l49_phase_size)*64+channel<rows ->
    wcv_native_value native shape plan t half image_a image_b value row channel.

Definition l49_compact_step native shape padded rows plan grid weights inputs :=
  wcv_step_with (l49_compact_tiles rows) grid
    (l49_compact_staged shape padded rows plan weights inputs) (l49_compact_values native shape rows plan)
    (l49_compact_outputs rows).
Definition l49_compact_run native shape padded rows plan grid weights inputs :=
  wcv_run_with (l49_compact_step native shape padded rows plan grid weights inputs).

Lemma l49_reorder_known : forall b p c,
  p<l49_phase_size -> c<64 ->
  l49_phase_reorder (tg_output_index l49_live_shape (b*64+c) p)=l49_phase_index b p c.
Proof.
  intros b p c P C. unfold l49_phase_reorder,tg_output_index.
  change (tg_out_plane l49_live_shape) with l49_phase_size.
  destruct (pt_divmod (b*64+c) _ p P) as [Row Position].
  destruct (pt_divmod b 64 c C) as [Batch Channel]. now rewrite Row,Position,Batch,Channel.
Qed.

Theorem l49_compact_run_covers : forall native shape padded rows plan grid weights inputs actions final b p c,
  0<grid -> b*64+c<rows -> p<l49_phase_size -> c<64 ->
  l49_compact_run native shape padded rows plan grid weights inputs actions wc_initial final ->
  wc_schedule_exhausted (l49_compact_tiles rows) grid final ->
  exists word, In (l49_phase_index b p c,word) (wc_log final).
Proof.
  intros native shape padded rows plan grid weights inputs acts final b p c Grid Rows P C Run End.
  unfold l49_compact_run,l49_compact_step in Run.
  eapply wc_finished_owner_publishes; [exact Run|exact End|].
  destruct (wc_volume_publication_cover l49_live_shape rows grid (b*64+c) p Grid
    ltac:(change (0<64);lia) Rows P) as [u [k [U [Live Owner]]]].
  exists u,k. split; [exact U|]. split; [exact Live|]. intros value.
  destruct (Owner value) as [word Present]. exists word. unfold l49_compact_outputs.
  apply in_map_iff. exists (tg_output_index l49_live_shape (b*64+c) p,word). split; [|exact Present].
  now rewrite l49_reorder_known.
Qed.

Definition l49_log_word_related params shape padded rows weights inputs address word :=
  exists batch position channel,
    batch*64+channel<rows /\ position<l49_phase_size /\ channel<64 /\ address=l49_phase_index batch position channel /\
    tc_output_related (tg_output_budget_at params shape weights inputs batch channel (padded position))
      (tg_source_chain shape weights inputs batch channel (padded position)) word.

Theorem l49_compact_run_budget : forall params native shape padded rows plan grid weights inputs actions start final,
  tc_profile_admissible params -> wgmma_tf32_numerical_conformance params native ->
  tg_shape_validb shape=true -> tg_out_channels shape=64 ->
  (forall p,p<l49_phase_size -> padded p<tg_out_plane shape) ->
  tc_words_valid weights -> tc_words_valid inputs -> wcf_words_below (wcf_weight_words shape) weights ->
  wcf_words_below (wcf_input_words shape rows) inputs ->
  l49_compact_run native shape padded rows plan grid weights inputs actions start final ->
  (forall address word,In (address,word) (wc_log start) -> l49_log_word_related params shape padded rows weights inputs address word) ->
  forall address word,In (address,word) (wc_log final) -> l49_log_word_related params shape padded rows weights inputs address word.
Proof.
  intros params native shape padded rows plan grid weights inputs actions start final Profile Doc Shape OC P WV XV W X Run.
  unfold l49_compact_run,l49_compact_step in Run.
  induction Run as [state|action rest state middle final Step Run IH]; [auto|].
  intros Old. apply IH. intros address word Present.
  destruct Step as [unit state a b value Unit t half Live Staged Values].
  simpl in Present. apply in_app_or in Present as [New|Existing]; [|now apply Old].
  apply (proj2 (in_rev _ _)) in New. unfold l49_compact_outputs in New.
  apply in_map_iff in New as [[orig word'] [Equal New]].
  unfold wcv_unit_outputs in New.
  apply in_flat_map in New as [row [R New]]. apply in_seq in R as [_ R].
  apply in_flat_map in New as [channel [C New]]. apply in_seq in C as [_ C].
  set (pixel:=wc_slot_pixel t (64*half+row)) in *.
  set (batch:=pixel/l49_phase_size) in *. set (pos:=pixel mod l49_phase_size) in *.
  change (channel<64) in C.
  unfold wcv_batch,wcv_position in New. fold pixel in New. fold l49_phase_size in New. fold batch pos in New.
  change (tg_out_channels l49_live_shape) with 64 in New.
  destruct ((batch*64+channel) <? rows) eqn:LiveRow in New; [|contradiction].
  apply Nat.ltb_lt in LiveRow. destruct New as [[= <- <-]|[]].
  assert (Position:pos<l49_phase_size) by (apply Nat.mod_upper_bound;vm_compute;discriminate).
  assert (Batch:batch<tg_active_batches shape rows).
  { unfold tg_active_batches. rewrite OC. assert (S batch<=(rows+64-1)/64)
      by (apply Nat.div_le_lower_bound;lia). lia. }
  injection Equal as <- <-.
  unfold l49_log_word_related. exists batch,pos,channel. split; [exact LiveRow|]. split; [exact Position|].
  split; [exact C|]. split; [now apply l49_reorder_known|].
  assert (Channel:channel<tg_out_channels shape) by now rewrite OC.
  exact (l49_compact_wgmma_word_budget params native shape rows weights inputs
    (wc_unit_plan plan (wc_unit_tile t half)) a b row channel batch (padded pos) (value row channel)
    Profile Doc Shape WV XV W X Batch (P _ Position) Channel
    (fun step k Steps K=>Staged row channel step k R C LiveRow Steps K)
    (Values row channel R C LiveRow)).
Qed.

Definition l49_persistent_output_word grid unit iteration row channel :=
  (128*(unit/2+iteration*grid)+64*(unit mod 2)+row)*64+channel.

Theorem l49_persistent_output_owner_unique : forall grid unit iteration row channel other count lane col,
  unit<2*grid -> other<2*grid -> row<64 -> lane<64 -> channel<64 -> col<64 ->
  l49_persistent_output_word grid unit iteration row channel=l49_persistent_output_word grid other count lane col ->
  unit=other /\ iteration=count /\ row=lane /\ channel=col.
Proof.
  intros grid unit iteration row channel other count lane col U V R L C C' Equal.
  set (left:=128*(unit/2+iteration*grid)+64*(unit mod 2)+row).
  set (right:=128*(other/2+count*grid)+64*(other mod 2)+lane).
  destruct (pt_divmod left 64 channel C) as [Lw Lc].
  destruct (pt_divmod right 64 col C') as [Rw Rc].
  unfold l49_persistent_output_word in Equal. fold left right in Equal.
  rewrite Equal,Rw in Lw. rewrite Equal,Rc in Lc.
  destruct (wcm_persistent_owner_unique grid unit iteration row other count lane U V R L (eq_sym Lw)) as [A [B E]].
  auto.
Qed.

Corollary l49_compact_run_zero : forall native shape padded plan grid weights inputs actions final,
  l49_compact_run native shape padded 0 plan grid weights inputs actions wc_initial final ->
  final=wc_initial /\ actions=[].
Proof.
  intros native shape padded plan grid weights inputs acts final Run.
  unfold l49_compact_run,l49_compact_step,l49_compact_tiles in Run.
  change (wcv_tiles l49_live_shape 0) with 0 in Run.
  eapply wc_run_empty_tiles. exact Run.
Qed.

Definition l49_slot_im2col_word ph pw volumes inputs t half row term :=
  let tap:=term/32 in
  i5_value (l49_im2col_map (Z.of_nat volumes)) (fun word=>inputs (Z.to_nat word))
    (l49_im2col_load 0%Z (Z.of_nat (128*t)) (Z.of_nat (tap mod S pw))
       (Z.of_nat (tap/S pw mod S ph)) (Z.of_nat (tap/S pw/S ph)))
    (Z.of_nat (64*half+row)) (Z.of_nat (term mod 32)).

Theorem l49_compact_staged_from_im2col : forall pd ph pw rows plan weights inputs t half image_a image_b,
  pd<2 -> ph<2 -> pw<2 ->
  let shape:=l49_phase_shape pd ph pw in
  let volumes:=tg_active_batches shape rows in
  let unit:=wc_unit_plan plan (wc_unit_tile t half) in
  (forall row step k, row<64 -> step<tg_steps shape -> k<8 ->
    image_a step (wg_k_address (wg_plan_a unit 0 step) row k)=
      l49_slot_im2col_word ph pw volumes inputs t half row (8*step+k)) ->
  (forall channel step k, channel<64 -> step<tg_steps shape -> k<8 ->
    image_b step (wg_k_address (wg_plan_b unit 0 step) channel k)=
      wc_unit_b shape weights (wg_index (wc_unit_shape shape) channel (8*step+k))) ->
  l49_compact_staged shape (l49_source_position pd ph pw) rows plan weights inputs t half image_a image_b.
Proof.
  intros pd ph pw rows plan weights inputs t half image_a image_b PD PH PW shape volumes unit Left Right.
  intros row channel step k pixel batch position unit' R C Active Step K. fold unit in unit'.
  split; [|now apply Right]. rewrite Left by assumption.
  unfold l49_slot_im2col_word,l49_source_position.
  assert (Pos:position<16384) by (apply Nat.mod_upper_bound;vm_compute;discriminate).
  assert (D:position/1024<16) by (apply Nat.Div0.div_lt_upper_bound;exact Pos).
  assert (H:(position/32) mod 32<32) by (apply Nat.mod_upper_bound;lia).
  assert (W:position mod 32<32) by (apply Nat.mod_upper_bound;lia).
  assert (Word:8*step+k<tg_terms shape).
  { unfold shape. rewrite <-l49_contraction_steps_exact by assumption. fold shape. lia. }
  assert (Batch:batch<volumes).
  { unfold volumes,tg_active_batches. change (tg_out_channels shape) with 64.
    assert (S batch<=(rows+64-1)/64) by (apply Nat.div_le_lower_bound;lia). lia. }
  apply l49_flat_im2col_load_is_padded_source; try assumption.
  rewrite <-Nat2Z.inj_add. change (128*t+ (64*half+row)) with pixel.
  exact (f_equal Z.of_nat (eq_sym (l49_pixel_coordinates pixel))).
Qed.

Definition l49_compact_unit_input shape padded inputs t half index :=
  let row:=index/wc_depth shape in let term:=index mod wc_depth shape in
  let pixel:=wc_slot_pixel t (64*half+row) in
  wcv_raw shape inputs (pixel/l49_phase_size) (padded (pixel mod l49_phase_size)) term.

Theorem l49_compact_progress : forall native shape padded rows grid weights inputs,
  wgmma_tf32_native_responds native -> tc_words_valid weights -> tc_words_valid inputs ->
  tg_out_channels shape=64 -> 0<grid ->
  exists actions final,
    l49_compact_run native shape padded rows (wc_plan shape grid 0) grid weights inputs actions wc_initial final /\
    wc_schedule_exhausted (l49_compact_tiles rows) grid final /\
    forall batch position channel, batch*64+channel<rows -> position<l49_phase_size -> channel<64 ->
      exists word, In (l49_phase_index batch position channel,word) (wc_log final).
Proof.
  intros native shape padded rows grid weights inputs Responds W X OC Grid.
  destruct (wc_schedule_from_tiles grid (l49_compact_tiles rows)
    (l49_compact_staged shape padded rows (wc_plan shape grid 0) weights inputs)
    (l49_compact_values native shape rows (wc_plan shape grid 0)) (l49_compact_outputs rows) Grid)
    as [actions [final [Run End]]].
  - intros t half _ _. set (a_words:=l49_compact_unit_input shape padded inputs t half).
    assert (A:tc_words_valid a_words).
    { intros word. unfold a_words,l49_compact_unit_input,wcv_raw. destruct (_ && _)%bool; [apply X|change (0<=0<4294967296)%Z;lia]. }
    destruct (wc_raw_tile_ready native shape grid weights t half a_words Responds A W)
      as [a [b [value [Staged Values]]]].
    exists a,b,value. split.
    + intros row channel step k pixel batch position unit R C Active Step K.
      destruct (Staged step Step) as [Left Right]. split.
      * rewrite Left by assumption. unfold a_words,l49_compact_unit_input,wg_index.
        change (wg_depth (wc_unit_shape shape)) with (wc_depth shape).
        assert (Term:8*step+k<wc_depth shape) by (unfold wc_depth;lia).
        destruct (pt_divmod row _ (8*step+k) Term) as [Row TermAt]. now rewrite Row,TermAt.
      * apply Right;[now rewrite OC|exact K].
    + intros row channel R C _. apply Values;[exact R|now rewrite OC].
  - exists actions,final. split;[exact Run|]. split;[exact End|].
    intros batch position channel Active P C.
    eapply l49_compact_run_covers; eassumption.
Qed.
