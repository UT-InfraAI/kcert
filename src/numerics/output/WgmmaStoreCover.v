(** Publication covers for the volumetric, channel-fold and cropped stores.
    The output witnesses use the lists written by the machine actions. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import Tf32ConvContraction WgmmaConvContraction WgmmaConvVolume WgmmaConvUnguarded.
From Kcert.Analyses.wgmma Require Import WgmmaTileCover WgmmaConvFinishedCover WgmmaConvPhaseLayout.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.tf32conv Require Import WgmmaPhaseStoreRecipe.
From Kcert.Analyses.numerics Require Import WgmmaFoldMachine WgmmaFoldQuad WgmmaConvPremised.
From Kcert.Numerics.output Require Import WgmmaPhaseStoreRefinement.
Import ListNotations.
Open Scope nat_scope.

(** Unique decomposition of the flattened pixel into tile, consumer half and
    lane row, followed by the actual persistent block assignment. *)
Lemma wc_linear_owner pixel grid : 0<grid ->
  exists unit count m, unit<2*grid /\ m<64 /\
    unit/2+count*grid=pixel/128 /\
    128*(unit/2+count*grid)+64*(unit mod 2)+m=pixel.
Proof.
  intros G. set (t:=pixel/128);set (n:=pixel mod 128).
  assert (N:n<128) by (unfold n;apply Nat.mod_upper_bound;lia).
  assert (H:n/64<2) by (apply Nat.Div0.div_lt_upper_bound;lia).
  pose proof (Nat.mod_upper_bound t grid ltac:(lia)).
  destruct (wg_cover_digits 2 (t mod grid) (n/64) H) as [Q M].
  exists ((t mod grid)*2+n/64),(t/grid),(n mod 64).
  split;[nia|]. split;[apply Nat.mod_upper_bound;lia|]. rewrite Q,M.
  replace (t mod grid + t/grid*grid) with t by (pose proof (Nat.div_mod t grid ltac:(lia));nia).
  split;[reflexivity|]. pose proof (Nat.div_mod pixel 128 ltac:(lia)) as Px;fold t n in Px.
  pose proof (Nat.div_mod n 64 ltac:(lia));lia.
Qed.

Theorem wc_volume_publication_cover s rows grid row pos :
  0<grid -> 0<tg_out_channels s -> row<rows -> pos<tg_out_plane s ->
  exists unit count, unit<2*grid /\ let t:=unit/2+count*grid in t<wcv_tiles s rows /\
    forall value,exists word,In (tg_output_index s row pos,word) (wcv_unit_outputs s rows t (unit mod 2) value).
Proof.
  intros G OC R P. set (b:=row/tg_out_channels s);set (c:=row mod tg_out_channels s).
  set (pixel:=b*tg_out_plane s+pos). assert (B:b<tg_active_batches s rows) by (apply wg_cover_ceil;assumption).
  assert (C:c<tg_out_channels s) by (apply Nat.mod_upper_bound;lia).
  assert (Pix:pixel<tg_active_batches s rows*tg_out_plane s) by (apply wg_cover_flat;assumption).
  destruct (wc_linear_owner pixel grid G) as [u [j [m [U [M [T Addr]]]]]].
  set (t:=u/2+j*grid) in *. exists u,j.
  split;[exact U|]. cbv zeta;fold t. split.
  - rewrite T;unfold wcv_tiles. replace (tg_active_batches s rows*tg_out_plane s+127)
      with (tg_active_batches s rows*tg_out_plane s+128-1) by lia. apply wg_cover_ceil;lia.
  - intros value;exists (value m c). unfold wcv_unit_outputs. apply in_flat_map;exists m;split;[apply in_seq;lia|].
    apply in_flat_map;exists c;split;[apply in_seq;lia|].
    unfold wcv_batch,wcv_position,wc_slot_pixel.
    replace (128*t+(64*(u mod 2)+m)) with pixel by lia.
    destruct (wg_cover_digits _ b pos P) as [D E];fold pixel in D,E;rewrite D,E.
    replace (b*tg_out_channels s+c) with row by (unfold b,c;pose proof (Nat.div_mod row (tg_out_channels s) ltac:(lia));nia).
    rewrite (proj2 (Nat.ltb_lt _ _) R);simpl;auto.
Qed.

Theorem wcm_fold_publication_cover oc n plane images grid pixel bias scale :
  0<grid -> 1<=n -> pixel<images*(n*plane) ->
  exists unit count, unit<2*grid /\ let t:=unit/2+count*grid in
    t<(images*plane+127)/128 /\
    forall value,exists word,In (pixel,word) (wcm_tile_stores oc n plane images bias scale t (unit mod 2) value).
Proof.
  intros G N P. set (i:=pixel/n). set (a:=pixel mod n).
  assert (A:a<n) by (apply Nat.mod_upper_bound;lia).
  assert (Px:pixel=n*i+a) by (apply Nat.div_mod;lia).
  assert (I:i<images*plane) by (unfold i;apply Nat.Div0.div_lt_upper_bound;nia).
  destruct (wc_linear_owner i grid G) as [u [j [m [U [M [T Addr]]]]]].
  set (t:=u/2+j*grid) in *. exists u,j.
  split;[exact U|]. cbv zeta;fold t;split.
  - rewrite T. replace (images*plane+127) with (images*plane+128-1) by lia. apply wg_cover_ceil;lia.
  - intros value;exists (wcm_tile_word oc n a scale (wcm_lane_word bias scale (fun k=>value m (a*(oc/n)+k)))).
    unfold wcm_tile_stores;apply in_flat_map;exists m;split;[apply in_seq;lia|].
    rewrite Addr,(proj2 (Nat.ltb_lt _ _) I). apply in_map_iff. exists a. split;[rewrite Px;reflexivity|].
    apply in_seq;lia.
Qed.

Lemma wcm_fold_owner_unique t half m t' half' m' :
  half<2 -> half'<2 -> m<64 -> m'<64 ->
  128*t+64*half+m=128*t'+64*half'+m' ->
  t=t' /\ half=half' /\ m=m'.
Proof. intros;repeat split;lia. Qed.

Local Open Scope Z_scope.
Lemma wci_checked_axis_inverse dim extent off phase o :
  wci_axis_validb dim extent off phase=true -> 0<=o<extent -> phase=o mod 2 ->
  0<=o/2+off<dim.
Proof.
  unfold wci_axis_validb. rewrite !andb_true_iff,!Z.ltb_lt,!Z.leb_le.
  intros Valid O E. pose proof (Z.div_mod o 2 ltac:(lia)).
  pose proof (Z.div_pos o 2 ltac:(lia)). lia.
Qed.

(** Decode a requested logical address back to a live physical position.
    The checked extent inequalities supply both bounds needed by the crop
    inverse, including asymmetric odd extents and nonzero halo offsets. *)
Theorem wci_checked_store_cover s map row h w :
  wci_map_validb s map=true ->
  0<=h<wci_height map -> 0<=w<wci_width map ->
  wc_phase_y (wci_layout map)=h mod 2 -> wc_phase_x (wci_layout map)=w mod 2 ->
  exists pos, (pos<tg_out_plane s)%nat /\
    wc_phase_index s (wci_height map) (wci_width map) (wci_layout map) (tg_output_index s row pos)=
    Some ((Z.of_nat row*wci_height map+h)*wci_width map+w).
Proof.
  intros Valid H W Y X. unfold wci_map_validb in Valid. rewrite !andb_true_iff in Valid.
  destruct Valid as [[[[VY VX0] Plane] _] _].
  assert (VX:wci_axis_validb (wc_phase_pitch (wci_layout map)) (wci_width map) (wc_phase_left (wci_layout map))
    (wc_phase_x (wci_layout map))=true).
  { unfold wci_x in VX0;destruct (wci_fold map);[|exact VX0].
    apply wci_axis_valid_parity;[exact VX0|rewrite X;apply Z.mod_pos_bound;lia]. }
  apply Z.eqb_eq in Plane;rewrite tc_fast_z_spec in Plane.
  pose proof (wci_checked_axis_inverse _ _ _ _ _ VY H Y) as RY.
  pose proof (wci_checked_axis_inverse _ _ _ _ _ VX W X) as RX.
  set (pitch:=wc_phase_pitch (wci_layout map)) in *.
  set (y:=h/2+wc_phase_top (wci_layout map)) in *.
  set (x:=w/2+wc_phase_left (wci_layout map)) in *.
  assert (Pos:0<=y*pitch+x<Z.of_nat (tg_out_plane s)) by nia.
  exists (Z.to_nat (y*pitch+x)). assert (Bound:(Z.to_nat (y*pitch+x)<tg_out_plane s)%nat) by lia.
  split;[exact Bound|]. unfold wc_phase_index,wc_store_index,tg_output_index.
  destruct (wg_cover_digits _ row _ Bound) as [D M]. rewrite D,M,Z2Nat.id by lia.
  unfold x,y,pitch. eapply wc_phase_store_inverse;eassumption.
Qed.

Theorem wci_phase_log_cover s m rows (tail:nat->Z->Z) log row h w :
  wci_map_validb s m=true -> (row<rows)%nat ->
  0<=h<wci_height m -> 0<=w<wci_width m ->
  wc_phase_y (wci_layout m)=h mod 2 -> wc_phase_x (wci_layout m)=w mod 2 ->
  (forall r pos,(r<rows)%nat -> (pos<tg_out_plane s)%nat ->
     exists v,In (tg_output_index s r pos,v) log) ->
  exists stored,In ((Z.of_nat row*wci_height m+h)*wci_width m+w,stored)
    (wc_phase_log s (wci_height m) (wci_width m) (wci_layout m) tail log).
Proof.
  intros Valid R H W Y X Complete.
  destruct (wci_checked_store_cover s m row h w Valid H W Y X) as [pos [P Addr]].
  destruct (Complete row pos R P) as [raw Written].
  exists (tail (tg_output_index s row pos) raw). unfold wc_phase_log,wc_store_log. unfold wc_phase_index in Addr. apply in_flat_map.
  exists (tg_output_index s row pos,raw);split;[exact Written|]. rewrite Addr;simpl;auto.
Qed.

(** The fold store (#1083): output [(h, w)] of row [row] is written by folded row [2*row + w mod 2]. The W axis
    is checked at parity 0, which covers both W parities. *)
Theorem wci_fold_log_cover s m rows (tail:nat->Z->Z) log row h w :
  wci_map_validb s m=true -> wci_fold m=true -> (2*row+Z.to_nat (w mod 2)<rows)%nat ->
  0<=h<wci_height m -> 0<=w<wci_width m -> wc_phase_y (wci_layout m)=h mod 2 ->
  (forall r pos,(r<rows)%nat -> (pos<tg_out_plane s)%nat ->
     exists v,In (tg_output_index s r pos,v) log) ->
  exists stored,In ((Z.of_nat row*wci_height m+h)*wci_width m+w,stored)
    (wc_store_log s (wci_store m) tail log).
Proof.
  intros Valid Fold Rows H W Y Complete.
  pose proof (wci_fold_not_nhwc s m Valid Fold) as NotNhwc.
  unfold wci_map_validb in Valid. rewrite !andb_true_iff in Valid.
  destruct Valid as [[[[VY VX] Plane] _] _]. unfold wci_x in VX;rewrite Fold in VX.
  apply Z.eqb_eq in Plane;rewrite tc_fast_z_spec in Plane.
  pose proof (wci_checked_axis_inverse _ _ _ _ _ VY H Y) as RY.
  assert (RX:0<=w/2+wc_phase_left (wci_layout m)<wc_phase_pitch (wci_layout m)).
  { unfold wci_axis_validb in VX. rewrite !andb_true_iff,!Z.ltb_lt,!Z.leb_le in VX.
    pose proof (Z.div_mod w 2 ltac:(lia)). pose proof (Z.div_pos w 2 ltac:(lia)).
    pose proof (Z.mod_pos_bound w 2 ltac:(lia)). lia. }
  set (pitch:=wc_phase_pitch (wci_layout m)) in *.
  set (y:=h/2+wc_phase_top (wci_layout m)) in *.
  set (x:=w/2+wc_phase_left (wci_layout m)) in *.
  assert (Pos:0<=y*pitch+x<Z.of_nat (tg_out_plane s)) by nia.
  set (pos:=Z.to_nat (y*pitch+x)). assert (Bound:(pos<tg_out_plane s)%nat) by (unfold pos;lia).
  set (frow:=(2*row+Z.to_nat (w mod 2))%nat).
  destruct (Complete frow pos Rows Bound) as [raw Written].
  exists (tail (tg_output_index s frow pos) raw). unfold wc_store_log. apply in_flat_map.
  exists (tg_output_index s frow pos,raw);split;[exact Written|].
  unfold wc_store_index,wci_store,tg_output_index;rewrite NotNhwc,Fold.
  destruct (wg_cover_digits _ frow _ Bound) as [D M]. rewrite D,M.
  unfold pos;rewrite Z2Nat.id by lia.
  replace (Z.of_nat frow) with (2*Z.of_nat row+w mod 2) by (unfold frow;pose proof (Z.mod_pos_bound w 2 ltac:(lia));lia).
  unfold x,y,pitch. rewrite wc_fold_store_inverse by (lia||assumption). simpl;auto.
Qed.

(** The four parity classes, in row-major order.  Each class can have its
    own physical shape, crop offsets, epilogue and actual publication log. *)
Theorem wci_four_phase_logs_cover (shape:Z->Z->tg_shape) (maps:Z->Z->wci_map)
    (tail:Z->Z->nat->Z->Z) (logs:Z->Z->list (nat*Z)) rows height width :
  (forall y x,0<=y<2 -> 0<=x<2 ->
    let m:=maps y x in let s:=shape y x in
    wci_map_validb s m=true /\ wci_height m=height /\ wci_width m=width /\
    wc_phase_y (wci_layout m)=y /\ wc_phase_x (wci_layout m)=x /\
    forall r p,(r<rows)%nat -> (p<tg_out_plane s)%nat ->
       exists raw,In (tg_output_index s r p,raw) (logs y x)) ->
  forall r h w,(r<rows)%nat -> 0<=h<height -> 0<=w<width ->
    exists stored,In ((Z.of_nat r*height+h)*width+w,stored)
      (flat_map (fun yx=>let '(y,x):=yx in
        wc_phase_log (shape y x) height width (wci_layout (maps y x)) (tail y x) (logs y x))
          [(0,0);(0,1);(1,0);(1,1)]).
Proof.
  intros Plans r h w R H W.
  pose proof (Z.mod_pos_bound h 2 ltac:(lia)) as Y.
  pose proof (Z.mod_pos_bound w 2 ltac:(lia)) as X.
  destruct (Plans _ _ Y X) as [V [Height [Width [Py [Px Complete]]]]].
  set (py:=h mod 2) in *;set (px:=w mod 2) in *.
  destruct (wci_phase_log_cover (shape py px) (maps py px) rows (tail py px) (logs py px) r h w
    V R ltac:(rewrite Height;exact H) ltac:(rewrite Width;exact W) Py Px Complete) as [v InPhase].
  exists v;apply in_flat_map;exists (h mod 2,w mod 2);split.
  - assert (h mod 2=0 \/ h mod 2=1) as [A|A] by lia;
    assert (w mod 2=0 \/ w mod 2=1) as [B|B] by lia;rewrite A,B;simpl;auto.
  - cbv iota;rewrite Height,Width in InPhase;exact InPhase.
Qed.

Local Open Scope nat_scope.
Theorem wc_planar_finished_covers native free s g rows plan grid w x acts final :
  wc_geometry_validb g=true -> tg_out_plane s=tg_out_h s*tg_out_w s ->
  0<grid -> 0<tg_out_channels s ->
  wcx_run native free s g rows plan grid w x acts final ->
  wc_schedule_exhausted (wc_tiles s g rows) grid final ->
  forall r p,r<rows -> p<tg_out_plane s -> exists word,In (tg_output_index s r p,word) (wc_log final).
Proof.
  intros Geo Plane G OC Run Done r p R P.
  pose proof (wc_plan_publication_cover _ _ _ _ _ _ Geo Plane G OC R P) as Owner.
  destruct free.
  - eapply wc_finished_owner_publishes;[exact Run|exact Done|exact Owner].
  - apply wc_guarded_run_as_publications in Run.
    eapply wc_finished_owner_publishes;[exact Run|exact Done|exact Owner].
Qed.

Theorem wc_volume_finished_covers native s rows plan grid w x acts final :
  0<grid -> 0<tg_out_channels s -> wcv_run native s rows plan grid w x acts wc_initial final ->
  wc_schedule_exhausted (wcv_tiles s rows) grid final ->
  forall r p,r<rows -> p<tg_out_plane s -> exists word,In (tg_output_index s r p,word) (wc_log final).
Proof.
  intros G OC Run Done r p R P. eapply wc_finished_owner_publishes;[exact Run|exact Done|].
  apply wc_volume_publication_cover;assumption.
Qed.

Theorem wcm_finished_covers native s g n images plan grid w x bias scale acts final :
  wc_linear g=true -> 0<tg_out_channels s -> 0<grid -> 1<=n ->
  wcm_fold_run native s g n images plan grid w x bias scale acts wc_initial final ->
  wc_schedule_exhausted (wc_tiles s g (images*tg_out_channels s)) grid final ->
  forall pixel,pixel<images*(n*tg_out_plane s) -> exists word,In (pixel,word) (wc_log final).
Proof.
  intros Linear OC G N Run Done pixel P. eapply wc_finished_owner_publishes;[exact Run|exact Done|].
  unfold wc_tiles;rewrite Linear.
  assert (Batches:tg_active_batches s (images*tg_out_channels s)=images).
  { unfold tg_active_batches. symmetry. apply Nat.div_unique with (tg_out_channels s-1);nia. }
  rewrite Batches;apply wcm_fold_publication_cover;assumption.
Qed.

(** No second persistent action can own this pixel, even when grid > 1. *)
Theorem wcm_persistent_owner_unique grid u j m v k n :
  u<2*grid -> v<2*grid -> m<64 -> n<64 ->
  128*(u/2+j*grid)+64*(u mod 2)+m=128*(v/2+k*grid)+64*(v mod 2)+n ->
  u=v /\ j=k /\ m=n.
Proof.
  intros U V M N E. pose proof (Nat.mod_upper_bound u 2 ltac:(lia)) as HU.
  pose proof (Nat.mod_upper_bound v 2 ltac:(lia)) as HV.
  destruct (wcm_fold_owner_unique _ _ _ _ _ _ HU HV M N E) as [Tile [Half Lane]].
  pose proof (Nat.div_mod u 2 ltac:(lia)) as DU.
  pose proof (Nat.div_mod v 2 ltac:(lia)) as DV.
  destruct (wg_cover_digits grid j (u/2) ltac:(lia)) as [D1 R1].
  destruct (wg_cover_digits grid k (v/2) ltac:(lia)) as [D2 R2].
  assert (Same:j*grid+u/2=k*grid+v/2) by lia.
  rewrite Same in D1,R1;repeat split;lia.
Qed.

Theorem wcm_pixel_fold_channels s g n images grid pixel bias scale :
  tg_shape_validb s=true -> tg_out_d s=1 -> wc_linear g=true -> wcm_channelsb (tg_out_channels s) n=true ->
  0<grid -> (n=1 \/ n=2) -> pixel<images*(n*tg_out_plane s) ->
  exists u j,u<2*grid /\ let t:=u/2+j*grid in t<(images*tg_out_plane s+127)/128 /\
    forall value,exists word,In (pixel,word)
      (wcm_tile_stores (tg_out_channels s) n (tg_out_plane s) images bias scale t (u mod 2) value) /\
      wcm_store_words s n images bias scale
        (wc_unit_outputs s g (images*tg_out_channels s) t (u mod 2) value) pixel word.
Proof.
  intros Valid D L OC G N P.
  destruct (wcm_fold_publication_cover (tg_out_channels s) n _ _ _ _ bias scale G ltac:(lia) P)
    as [u [j [U [T Publishes]]]].
  exists u,j;split;[exact U|];split;[exact T|]. intros value.
  destruct (Publishes value) as [word InTile];exists word;split;[exact InTile|].
  eapply wcm_tile_store_words;try eassumption;[nia|apply Nat.mod_upper_bound;lia].
Qed.
