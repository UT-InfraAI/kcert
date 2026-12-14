(** * The TMA store epilogue of the direct TF32 [wgmma] convolution kernel (study/compiler_requests/h100-wgmma-conv)

    With the store epilogue ([wc_tma_store_planb], emit/WgmmaConvPrinter.v), a consumer whose 64-slot half of the
    block tile is full ([wc_store_fullb]) does not store its outputs directly. It writes them to its own 32 KB
    shared buffer, word [oc*64 + m] for slot [64*half + m] and channel [oc], and one of its threads stores the buffer
    with one bulk tensor store, the box [(64, OC, 1)] at [(slot position of 64*half, 0, batch)] of the output viewed
    as the packed rank-3 tensor [(plane, OC, batches)] ([wc_store_epoch]). A half that is not full stores directly,
    as before.

    The global words this leaves are related to the declared source chain by the stage's budget
    ([wc_tma_store_outputs_related_at], [_documented]) under the TMA bulk-store premise
    ([tma_bulk_store_conformance], spec/target/TmaBulkStore.v; h100@v0, adopted 2026-11-15, pending device
    validation), a hypothesis of those theorems. Without the store epilogue no theorem here is used. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.target Require Import Tf32Numerics WgmmaTf32Numerics TmaBulkStore.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction WgmmaTf32Contraction WgmmaConvContraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaChain Tf32MmaOutput.
From Kcert.Analyses.wgmma Require Import WgmmaTf32Output.
From Kcert.Analyses.numerics Require Import Tf32ConvNumerics WgmmaConvNumerics.
Import ListNotations.
Open Scope nat_scope.

(** ** The epoch of a unit *)
Definition wc_store_box s g batches t half : bulk_box :=
  {|bb_o0:=wc_slot_position s g t (64*half);bb_o1:=0;bb_o2:=wc_tile_batch s g t;
    bb_d0:=64;bb_d1:=tg_out_channels s;bb_d2:=1;
    bb_n0:=tg_out_plane s;bb_n1:=tg_out_channels s;bb_n2:=batches|}.
Definition wc_store_epoch s g batches t half (value:nat->nat->Z) : bulk_epoch :=
  {|be_box:=wc_store_box s g batches t half;be_buffer:=fun k=>value (k mod 64) (k/64)|}.
(** A full half: a 64-pixel tile row segment (block tiles 128 x 1 or 64 x 2) whose slots are all active, of a
    batch whose channels are all active rows. *)
Definition wc_store_fullb s g rows t half :=
  negb (wc_linear g) && (Nat.eqb (wc_tw g) 128 || Nat.eqb (wc_tw g) 64) && Nat.ltb half 2 &&
  forallb (fun m=>wc_slot_activeb s g t (64*half+m)) (seq 0 64) &&
  Nat.leb (wc_tile_batch s g t*tg_out_channels s+tg_out_channels s) rows.
(** The printed epilogue stores a full half through TMA only when its box starts at a 16-byte multiple (the
    plane position of its first slot a multiple of 4 words): a tile-mode TMA copy with an unaligned inner start
    stops with an illegal instruction on the H100 (#588; the window-3 v7 fault). The other full halves store
    directly, so the halves stored through TMA are a subset of the full ones, which the theorems below cover. *)
Definition wc_store_alignedb s g t half := Nat.eqb (wc_slot_position s g t (64*half) mod 4) 0.
Definition wc_store_tmab s g rows t half := wc_store_fullb s g rows t half && wc_store_alignedb s g t half.
Lemma wc_store_tma_full : forall s g rows t half,wc_store_tmab s g rows t half=true -> wc_store_fullb s g rows t half=true.
Proof. intros s g rows t half T;unfold wc_store_tmab in T;apply andb_true_iff in T as [F _];exact F. Qed.

Lemma wc_store_tma_byte_aligned : forall s g rows t half,
  wc_store_tmab s g rows t half=true -> (4*wc_slot_position s g t (64*half)) mod 16=0.
Proof.
  intros s g rows t half Store;unfold wc_store_tmab in Store;apply andb_true_iff in Store as [_ Aligned].
  unfold wc_store_alignedb in Aligned;apply Nat.eqb_eq in Aligned.
  set (position:=wc_slot_position s g t (64*half)) in *.
  pose proof (Nat.div_mod_eq position 4) as Position;rewrite Aligned in Position.
  replace (4*position) with ((position/4)*16) by lia.
  apply Nat.Div0.mod_mul.
Qed.

(** ** Geometry *)
(** The slots of a half of a 128 x 1 or 64 x 2 tile are consecutive positions of one output row. *)
Lemma wc_store_slot_position : forall s g t half m,wc_linear g=false ->
  (wc_tw g=128 \/ wc_tw g=64) -> half<2 -> m<64 ->
  wc_slot_position s g t (64*half+m)=wc_slot_position s g t (64*half)+m.
Proof.
  intros s g t half m Lin Tw Half M;unfold wc_slot_position,wc_slot_oh,wc_slot_ow;rewrite Lin.
  destruct Tw as [Tw|Tw];rewrite Tw.
  - rewrite (Nat.div_small (64*half+m) 128) by lia;rewrite (Nat.div_small (64*half) 128) by lia.
    rewrite (Nat.mod_small (64*half+m) 128) by lia;rewrite (Nat.mod_small (64*half) 128) by lia;lia.
  - replace (64*half+m) with (m+half*64) by lia;replace (64*half) with (0+half*64) by lia.
    rewrite !Nat.div_add,!Nat.Div0.mod_add by lia.
    rewrite (Nat.div_small m 64),(Nat.mod_small m 64),Nat.Div0.div_0_l,Nat.Div0.mod_0_l by lia;lia.
Qed.

Lemma wc_slot_position_plane : forall s g t n,0<tg_out_d s -> wc_slot_activeb s g t n=true ->
  wc_slot_position s g t n<tg_out_plane s.
Proof.
  intros s g t n D Active;unfold wc_slot_activeb in Active;apply andb_true_iff in Active as (H&W).
  apply Nat.ltb_lt in H,W;unfold wc_slot_position,tg_out_plane.
  assert (wc_slot_oh s g t n*tg_out_w s+wc_slot_ow s g t n<tg_out_h s*tg_out_w s) by nia;nia.
Qed.

Lemma wc_store_epoch_value : forall s g batches t half value gw,
  bulk_epoch_value (wc_store_epoch s g batches t half value) gw=
  let P:=tg_out_plane s in let OC:=tg_out_channels s in let o0:=wc_slot_position s g t (64*half) in
  let b:=wc_tile_batch s g t in
  if Nat.ltb gw (P*OC*batches) && bulk_inside o0 64 (gw mod P) && bulk_inside 0 OC ((gw/P) mod OC) &&
    bulk_inside b 1 (gw/(P*OC))
  then Some (value ((gw mod P-o0+64*((gw/P) mod OC-0+OC*(gw/(P*OC)-b))) mod 64)
    ((gw mod P-o0+64*((gw/P) mod OC-0+OC*(gw/(P*OC)-b)))/64)) else None.
Proof. reflexivity. Qed.

(** Every word a full half's epoch stores is a word the unit publishes, at the same output index. *)
Theorem wc_store_epoch_published : forall s g rows batches t half value gw v,
  0<tg_out_d s -> 0<tg_out_channels s -> wc_store_fullb s g rows t half=true ->
  bulk_epoch_value (wc_store_epoch s g batches t half value) gw=Some v ->
  In (gw,v) (wc_unit_outputs s g rows t half value).
Proof.
  intros s g rows batches t half value gw v D Oc Full Stored.
  unfold wc_store_fullb in Full;apply andb_true_iff in Full as (Full&Rows);apply andb_true_iff in Full as (Full&Active).
  apply andb_true_iff in Full as (Tw&Half);apply Nat.ltb_lt in Half;apply Nat.leb_le in Rows.
  apply andb_true_iff in Tw as (Lin&Tw);apply negb_true_iff in Lin.
  assert (Tw':wc_tw g=128 \/ wc_tw g=64) by (apply orb_true_iff in Tw as [E|E];apply Nat.eqb_eq in E;auto).
  rewrite forallb_forall in Active.
  rewrite wc_store_epoch_value in Stored;cbv zeta in Stored.
  set (P:=tg_out_plane s) in *;set (OC:=tg_out_channels s) in *;set (b:=wc_tile_batch s g t) in *.
  set (o0:=wc_slot_position s g t (64*half)) in *.
  assert (Pp:0<P).
  { pose proof (Active 0 ltac:(apply in_seq;lia)) as A0.
    pose proof (wc_slot_position_plane s g t (64*half+0) D A0);unfold P;lia. }
  destruct (Nat.ltb gw (P*OC*batches) && bulk_inside o0 64 (gw mod P) && bulk_inside 0 OC ((gw/P) mod OC) &&
    bulk_inside b 1 (gw/(P*OC))) eqn:Inside;[|discriminate].
  apply (f_equal (fun o=>match o with Some z=>z | None=>0%Z end)) in Stored;cbv beta iota in Stored.
  unfold bulk_inside in Inside;repeat rewrite andb_true_iff in Inside.
  destruct Inside as (((_&(I0a&I0b))&(_&I1))&(I2a&I2b)).
  apply Nat.leb_le in I0a,I2a;apply Nat.ltb_lt in I0b,I1,I2b.
  set (m:=gw mod P-o0) in *;set (oc:=(gw/P) mod OC) in *.
  assert (I2:gw/(P*OC)=b) by lia.
  assert (M:m<64) by lia.
  assert (OcLt:oc<OC) by (unfold oc;apply Nat.mod_upper_bound;lia).
  assert (Word:(m+64*(oc-0+OC*(gw/(P*OC)-b)))=m+oc*64) by (rewrite I2;lia).
  rewrite Word,Nat.Div0.mod_add,Nat.div_add,(Nat.mod_small m 64),(Nat.div_small m 64) in Stored by lia.
  rewrite Nat.add_0_l in Stored.
  unfold wc_unit_outputs;fold b OC.
  apply in_flat_map;exists m;split;[apply in_seq;lia|].
  apply in_flat_map;exists oc;split;[apply in_seq;lia|].
  unfold wc_slot_batch;rewrite Lin;fold b.
  rewrite (Active m ltac:(apply in_seq;lia));cbn [andb].
  replace (Nat.ltb (b*OC+oc) rows) with true by (symmetry;apply Nat.ltb_lt;lia).
  left;f_equal;[|exact Stored].
  unfold tg_output_index;fold P.
  rewrite (wc_store_slot_position s g t half m Lin Tw' Half M);fold o0.
  assert (Recon:gw=gw mod P+P*((gw/P) mod OC+OC*(gw/(P*OC)))).
  { rewrite <- Nat.Div0.div_div.
    pose proof (Nat.div_mod_eq gw P) as E1;pose proof (Nat.div_mod_eq (gw/P) OC) as E2.
    assert (E3:gw/P=(gw/P) mod OC+OC*(gw/P/OC)) by lia;rewrite <- E3;lia. }
  rewrite Recon;fold oc;rewrite I2;unfold m;lia.
Qed.

(** Every live word of a full half is covered by its packed output box. *)
Lemma wc_store_epoch_covers : forall s g rows batches t half value m oc,
  0<tg_out_d s -> 0<tg_out_channels s ->
  rows<=batches*tg_out_channels s -> wc_store_fullb s g rows t half=true ->
  m<64 -> oc<tg_out_channels s ->
  bulk_epoch_value (wc_store_epoch s g batches t half value)
    (tg_output_index s (wc_tile_batch s g t*tg_out_channels s+oc)
      (wc_slot_position s g t (64*half+m)))=Some (value m oc).
Proof.
  intros s g rows batches t half value m oc Depth Channels Capacity Full M Oc.
  unfold wc_store_fullb in Full;repeat rewrite andb_true_iff in Full.
  destruct Full as ((((Linear&TileWidth)&Half)&Active)&Rows).
  apply negb_true_iff in Linear;apply Nat.ltb_lt in Half;apply Nat.leb_le in Rows.
  assert (Width:wc_tw g=128 \/ wc_tw g=64)
    by (apply orb_true_iff in TileWidth as [E|E];apply Nat.eqb_eq in E;auto).
  apply forallb_forall with (x:=m) in Active;[|apply in_seq;lia].
  pose proof (wc_store_slot_position s g t half m Linear Width Half M) as Position.
  pose proof (wc_slot_position_plane s g t _ Depth Active) as InPlane.
  set (p:=tg_out_plane s) in *;set (c:=tg_out_channels s) in *;
    set (b:=wc_tile_batch s g t) in *;set (o:=wc_slot_position s g t (64*half)) in *.
  assert (Bp:b<batches) by nia.
  assert (Pp:0<p) by lia.
  rewrite wc_store_epoch_value,Position;cbv zeta.
  unfold tg_output_index;fold p c b o.
  set (i:=(b*c+oc)*p+(o+m)).
  assert (Bound:i<p*c*batches) by (unfold i;nia).
  assert (Q:i/p=b*c+oc).
  { unfold i;replace ((b*c+oc)*p+(o+m)) with (o+m+(b*c+oc)*p) by lia.
    rewrite Nat.div_add by lia;rewrite Nat.div_small by lia;lia. }
  assert (R:i mod p=o+m).
  { unfold i;replace ((b*c+oc)*p+(o+m)) with (o+m+(b*c+oc)*p) by lia.
    rewrite Nat.Div0.mod_add,Nat.mod_small by lia;reflexivity. }
  assert (Qc:(i/p) mod c=oc).
  { rewrite Q;replace (b*c+oc) with (oc+b*c) by lia.
    rewrite Nat.Div0.mod_add,Nat.mod_small by lia;reflexivity. }
  assert (Qb:i/(p*c)=b).
  { rewrite <-Nat.Div0.div_div,Q;replace (b*c+oc) with (oc+b*c) by lia.
    rewrite Nat.div_add by lia;rewrite Nat.div_small by lia;lia. }
  rewrite R,Qc,Qb,(proj2 (Nat.ltb_lt _ _) Bound).
  assert (I0:bulk_inside o 64 (o+m)=true) by
    (unfold bulk_inside;apply andb_true_iff;split;[apply Nat.leb_le|apply Nat.ltb_lt];lia).
  assert (I1:bulk_inside 0 c oc=true) by
    (unfold bulk_inside;apply andb_true_iff;split;[apply Nat.leb_le|apply Nat.ltb_lt];lia).
  assert (I2:bulk_inside b 1 b=true) by
    (unfold bulk_inside;apply andb_true_iff;split;[apply Nat.leb_le|apply Nat.ltb_lt];lia).
  rewrite I0,I1,I2.
  replace (o+m-o+64*(oc-0+c*(b-b))) with (m+oc*64) by lia.
  rewrite Nat.Div0.mod_add,Nat.div_add,(Nat.mod_small m 64),(Nat.div_small m 64) by lia.
  reflexivity.
Qed.

(** Aligned full-half epochs publish exactly the same words as the direct unit. *)
Theorem wc_store_aligned_epoch_matches_unit : forall s g rows batches t half value gw word,
  0<tg_out_d s -> 0<tg_out_channels s -> rows<=batches*tg_out_channels s ->
  wc_store_tmab s g rows t half=true ->
  bulk_epoch_value (wc_store_epoch s g batches t half value) gw=Some word <->
  In (gw,word) (wc_unit_outputs s g rows t half value).
Proof.
  intros s g rows batches t half value gw word Depth Channels Capacity Stored.
  pose proof (wc_store_tma_full _ _ _ _ _ Stored) as Full.
  split.
  - eapply wc_store_epoch_published;eassumption.
  - intros Output;unfold wc_unit_outputs in Output.
    apply in_flat_map in Output as [m [M Output]].
    apply in_flat_map in Output as [oc [Oc Output]].
    apply in_seq in M,Oc.
    destruct (wc_slot_activeb s g t (64*half+m) && (_ <? rows)) eqn:Live;[|contradiction].
    destruct Output as [Output|[]];injection Output as <- <-.
    pose proof Full as Rectangular;unfold wc_store_fullb in Rectangular.
    repeat rewrite andb_true_iff in Rectangular.
    destruct Rectangular as ((((Linear&_)&_)&_)&_).
    apply negb_true_iff in Linear.
    unfold wc_slot_batch;rewrite Linear.
    eapply wc_store_epoch_covers;try eassumption;lia.
Qed.

(** ** The published words after the epilogue
    A run of the store epochs [prog] whose stored words are published words of a machine run ([wc_store_epoch_published]
    gives it for the printed epochs) leaves every global word either unchanged or related to the declared source
    chain by the stage's budget. The bulk-store premise is a hypothesis. *)
Theorem wc_tma_store_outputs_related_at : forall params,tc_profile_admissible params ->
  forall native device s g rows plan grid w x actions final prog init out,
  tg_shape_validb s=true -> tc_words_valid w -> tc_words_valid x ->
  wgmma_tf32_numerical_conformance params native -> tma_bulk_store_conformance device ->
  wc_run native s g rows plan grid w x actions wc_initial final ->
  (forall ep,In ep prog -> forall gw v,bulk_epoch_value ep gw=Some v -> In (gw,v) (wc_log final)) ->
  device prog init out ->
  forall gw,(out gw=init gw /\ bulk_stored prog gw=None) \/ wc_published_related params s w x rows gw (out gw).
Proof.
  intros params Admissible native device s g rows plan grid w x actions final prog init out ShapeValid Wv Xv Conforming
    Stores Run Published Device gw.
  destruct (tma_bulk_store_final device Stores prog init out Device gw) as [Unchanged|(ep&v&Member&Value&Out)];
    [left;exact Unchanged|right].
  rewrite Out;exact (wc_initial_run_outputs_related_at params Admissible native s g rows plan grid w x actions final
    ShapeValid Wv Xv Conforming Run gw v (Published ep Member gw v Value)).
Qed.
(** The h100@v0 instance: the documented wgmma envelope and the adopted bulk-store premise. *)
Theorem wc_tma_store_outputs_related_documented : forall native device s g rows plan grid w x actions final prog init out,
  h100_wgmma_tf32_documented_conformance native -> h100_tma_bulk_store_conformance device ->
  tg_shape_validb s=true -> tc_words_valid w -> tc_words_valid x ->
  wc_run native s g rows plan grid w x actions wc_initial final ->
  (forall ep,In ep prog -> forall gw v,bulk_epoch_value ep gw=Some v -> In (gw,v) (wc_log final)) ->
  device prog init out ->
  forall gw,(out gw=init gw /\ bulk_stored prog gw=None) \/
    wc_published_related wgmma_tf32_documented_parameters s w x rows gw (out gw).
Proof.
  intros native device s g rows plan grid w x actions final prog init out Conforming Stores ShapeValid Wv Xv Run
    Published Device.
  exact (wc_tma_store_outputs_related_at _ wgmma_documented_admissible native device s g rows plan grid w x actions final
    prog init out ShapeValid Wv Xv Conforming Stores Run Published Device).
Qed.
