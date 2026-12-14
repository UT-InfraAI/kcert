(** The inverse of the persistent WGMMA store schedule.  The witnesses below
    index the actual tile publication lists, independently of instruction
    response, operand guards, initial memory, and the numerical envelope. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.machine Require Import WgmmaTf32Contraction WgmmaWideContraction
  WgmmaSplitTf32Contraction Tf32ConvContraction WgmmaConvContraction.
From Kcert.Analyses.wgmma Require Import WgmmaLayout.
Import ListNotations.
Open Scope nat_scope.

Lemma wg_cover_digits width major minor : minor < width ->
  (major*width+minor)/width = major /\ (major*width+minor) mod width = minor.
Proof.
  intros H; split; symmetry.
  - apply Nat.div_unique with minor; nia.
  - apply Nat.mod_unique with major; nia.
Qed.

Lemma wg_cover_ceil i extent width : i < extent -> 0 < width ->
  i/width < (extent+width-1)/width.
Proof.
  intros I W. apply Nat.div_le_lower_bound; [lia|].
  pose proof (Nat.div_mod i width ltac:(lia)). nia.
Qed.

Lemma wg_cover_flat major minor count width : major<count -> minor<width ->
  major*width+minor<count*width.
Proof. intros A B; nia. Qed.

(** Every live GEMM coordinate has a reachable block-tile ordinal and a
    consumer register in that tile.  In particular, a short final 64-row
    half never needs an action for a nonexistent sibling half. *)
Theorem wp_output_tile_owner s grid row col :
  0<grid -> wg_tile_n_validb (wg_tile_n s)=true ->
  row<wg_rows s -> col<wg_cols s ->
  exists unit count thread reg,
    unit<ww_units grid /\ ww_block_tile grid unit count<ww_block_tiles s /\
    let tile:=ww_unit_tile s grid unit count in
    tile<wg_tiles s /\ thread<128 /\ reg<wg_d_registers (wg_tile_n s) /\
    wg_tile_row s tile+wg_d_row thread reg=row /\
    wg_tile_col s tile+wg_d_col thread reg=col.
Proof.
  intros G N R C. pose proof (wg_tile_n_validb_spec _ N) as [_ [Npos _]].
  set (rt:=row/64). set (ct:=col/wg_tile_n s). set (cols:=wg_col_tiles s).
  assert (RC:rt<wg_row_tiles s) by (unfold rt,wg_row_tiles;replace (wg_rows s+63) with (wg_rows s+64-1) by lia;apply (wg_cover_ceil row (wg_rows s) 64 R);lia).
  assert (CC:ct<cols) by (unfold ct,cols,wg_col_tiles;apply wg_cover_ceil;lia).
  assert (Pair:rt/2<ww_row_pairs s) by
    (unfold ww_row_pairs;replace (wg_row_tiles s+1) with (wg_row_tiles s+2-1) by lia;apply wg_cover_ceil;lia).
  set (bt:=(rt/2)*cols+ct). set (unit:=2*(bt mod grid)+rt mod 2).
  pose proof (Nat.mod_upper_bound bt grid ltac:(lia)) as Bid.
  pose proof (Nat.mod_upper_bound rt 2 ltac:(lia)) as Half.
  destruct (wg_cover_digits 2 (bt mod grid) (rt mod 2) Half) as [U V].
  replace ((bt mod grid)*2+rt mod 2) with unit in U,V by (unfold unit;lia).
  assert (Block:ww_block_tile grid unit (bt/grid)=bt).
  { unfold ww_block_tile;rewrite U;pose proof (Nat.div_mod bt grid ltac:(lia));nia. }
  destruct (wg_cover_digits cols (rt/2) ct CC) as [Bq Br].
  fold bt in Bq,Br.
  assert (Tile:ww_unit_tile s grid unit (bt/grid)=rt*cols+ct).
  { unfold ww_unit_tile;rewrite Block;fold cols;rewrite Bq,Br,V.
    rewrite <- (Nat.div_mod rt 2 ltac:(lia));reflexivity. }
  assert (Dr:row mod 64<64) by (apply Nat.mod_upper_bound;lia).
  assert (Dc:col mod wg_tile_n s<wg_tile_n s) by (apply Nat.mod_upper_bound;lia).
  destruct (wg_d_owned_once _ N _ _ Dr Dc) as [t [i [T [I [Tr [Ic _]]]]]].
  exists unit,(bt/grid),t,i. split;[unfold unit,ww_units;lia|].
  split;[rewrite Block;unfold bt,ww_block_tiles;apply wg_cover_flat;assumption|].
  cbv zeta;rewrite Tile. split;[unfold wg_tiles;apply wg_cover_flat;assumption|].
  split;[exact T|]. split;[exact I|].
  destruct (wg_cover_digits cols rt ct CC) as [Q M].
  unfold wg_tile_row,wg_tile_col;fold cols;rewrite Q,M,Tr,Ic.
  unfold rt,ct;split; symmetry;apply Nat.div_mod;lia.
Qed.

Lemma wp_tile_publishes s tile (value:nat->nat->Z) t i row col :
  t<128 -> i<wg_d_registers (wg_tile_n s) ->
  wg_tile_row s tile+wg_d_row t i=row -> wg_tile_col s tile+wg_d_col t i=col ->
  row<wg_rows s -> col<wg_cols s ->
  In (wg_output_index s row col,value t i) (wg_tile_outputs s tile value).
Proof.
  intros T I R C Row Col. unfold wg_tile_outputs;apply in_flat_map.
  exists t;split;[apply in_seq;lia|]. apply in_flat_map;exists i;split;[apply in_seq;lia|].
  rewrite R,C,(proj2 (Nat.ltb_lt _ _) Row),(proj2 (Nat.ltb_lt _ _) Col);simpl;auto.
Qed.

Theorem wp_plan_publication_cover s grid row col (value:nat->nat->nat->Z) :
  0<grid -> wg_tile_n_validb (wg_tile_n s)=true ->
  row<wg_rows s -> col<wg_cols s ->
  exists unit count word,
    unit<ww_units grid /\ ww_block_tile grid unit count<ww_block_tiles s /\
    let tile:=ww_unit_tile s grid unit count in tile<wg_tiles s /\
    In (wg_output_index s row col,word) (wg_tile_outputs s tile (value tile)).
Proof.
  intros G N R C. destruct (wp_output_tile_owner s grid row col G N R C)
    as [u [k [t [i [U [B [T [Th [Reg [Row Col]]]]]]]]]].
  exists u,k,(value (ww_unit_tile s grid u k) t i).
  repeat split;try assumption. eapply wp_tile_publishes;eassumption.
Qed.

(** Every expanded instruction step belongs to exactly one promotion group,
    including the short last group.  The reduction is [wsp_promoted] in the
    machine, a fold over these groups in ascending order. *)
Theorem wpi_step_group_iff s st g : st<wg_steps (wsp_shape s) ->
  (g<wsp_groups s /\ In st (wsp_group_steps s g) <-> g=st/wsp_group).
Proof.
  intros Active. unfold wsp_group_steps,wsp_groups. rewrite in_seq.
  assert (W:0<wsp_group) by (unfold wsp_group;lia).
  pose proof (Nat.div_mod st wsp_group ltac:(lia)) as D.
  pose proof (Nat.mod_upper_bound st wsp_group ltac:(lia)) as M.
  split.
  - intros [_ [Lo Hi]]. apply Nat.div_unique with (st-wsp_group*g);
      pose proof (Nat.le_min_l wsp_group (wg_steps (wsp_shape s)-wsp_group*g));nia.
  - intros ->. split;[apply wg_cover_ceil;lia|].
    split;[nia|]. rewrite <- Nat.add_min_distr_l. apply Nat.min_glb_lt;nia.
Qed.
(** Both convolution geometries use two 64-slot consumer halves.  In the
    linear case a tile may straddle an image boundary.  In the rectangular
    case the two independent quotients select the spatial block. *)
Theorem wc_spatial_slot_cover s g rows b h w :
  wc_geometry_validb g=true -> tg_out_plane s=tg_out_h s*tg_out_w s ->
  b<tg_active_batches s rows -> h<tg_out_h s -> w<tg_out_w s ->
  exists tile slot, tile<wc_tiles s g rows /\ slot<128 /\
    wc_slot_batch s g tile slot=b /\ wc_slot_oh s g tile slot=h /\ wc_slot_ow s g tile slot=w.
Proof.
  intros Geometry Plane Batch H W. unfold wc_geometry_validb in Geometry.
  apply andb_true_iff in Geometry as [Tw Area];apply Nat.ltb_lt in Tw;apply Nat.eqb_eq in Area.
  assert (Th:0<wc_th g) by nia.
  destruct (wc_linear g) eqn:L.
  - set (pos:=h*tg_out_w s+w). set (pixel:=b*tg_out_plane s+pos).
    assert (P:pos<tg_out_plane s) by (rewrite Plane;apply wg_cover_flat;assumption).
    assert (Pixel:pixel<tg_active_batches s rows*tg_out_plane s) by (apply wg_cover_flat;assumption).
    exists (pixel/128),(pixel mod 128). unfold wc_tiles,wc_slot_batch,wc_slot_oh,wc_slot_ow,wc_slot_pixel.
    rewrite L. replace (128*(pixel/128)+pixel mod 128) with pixel by (apply Nat.div_mod;lia).
    destruct (wg_cover_digits (tg_out_plane s) b pos P) as [B PP];fold pixel in B,PP.
    destruct (wg_cover_digits (tg_out_w s) h w W) as [Y X];fold pos in Y,X.
    replace (tg_active_batches s rows*tg_out_plane s+127) with (tg_active_batches s rows*tg_out_plane s+128-1) by lia.
    rewrite PP. split;[apply (wg_cover_ceil pixel _ 128 Pixel);lia|].
    split;[apply Nat.mod_upper_bound;lia|]. split;[exact B|]. split;[exact Y|].
    replace pixel with ((b*tg_out_h s+h)*tg_out_w s+w) by (unfold pixel,pos;rewrite Plane;nia).
    exact (proj2 (wg_cover_digits _ _ w W)).
  - set (cols:=wc_col_tiles s g). set (tiles:=wc_tiles_per_batch s g).
    set (inner:=(h/wc_th g)*cols+w/wc_tw g).
    assert (CY:w/wc_tw g<cols) by (unfold cols,wc_col_tiles;apply wg_cover_ceil;lia).
    assert (RY:h/wc_th g<wc_row_tiles s g) by (unfold wc_row_tiles;apply wg_cover_ceil;lia).
    assert (Inner:inner<tiles) by (unfold inner,tiles,wc_tiles_per_batch;apply wg_cover_flat;assumption).
    set (tile:=b*tiles+inner). set (slot:=(h mod wc_th g)*wc_tw g+w mod wc_tw g).
    pose proof (Nat.mod_upper_bound h (wc_th g) ltac:(lia)) as Hy.
    pose proof (Nat.mod_upper_bound w (wc_tw g) ltac:(lia)) as Wx.
    destruct (wg_cover_digits tiles b inner Inner) as [BQ BR];fold tile in BQ,BR.
    destruct (wg_cover_digits cols (h/wc_th g) (w/wc_tw g) CY) as [IQ IR];fold inner in IQ,IR.
    destruct (wg_cover_digits (wc_tw g) (h mod wc_th g) (w mod wc_tw g) Wx) as [SQ SR];fold slot in SQ,SR.
    exists tile,slot. unfold wc_tiles,wc_slot_batch,wc_slot_oh,wc_slot_ow,
      wc_tile_batch,wc_tile_oh0,wc_tile_ow0. rewrite L;fold cols tiles.
    split;[apply wg_cover_flat;assumption|].
    split;[unfold slot;replace 128 with (wc_th g*wc_tw g) by nia;apply wg_cover_flat;assumption|].
    rewrite BQ,BR,IQ,IR,SQ,SR. pose proof (Nat.div_mod h (wc_th g) ltac:(lia)).
    pose proof (Nat.div_mod w (wc_tw g) ltac:(lia));repeat split;nia.
Qed.

Theorem wc_output_slot_owner s g rows row pos :
  wc_geometry_validb g=true -> tg_out_plane s=tg_out_h s*tg_out_w s ->
  0<tg_out_channels s -> row<rows -> pos<tg_out_plane s ->
  exists tile slot oc, tile<wc_tiles s g rows /\ slot<128 /\ oc<tg_out_channels s /\
    wc_slot_activeb s g tile slot=true /\
    wc_slot_batch s g tile slot*tg_out_channels s+oc=row /\ wc_slot_position s g tile slot=pos.
Proof.
  intros Geo Plane OC R P.
  assert (Batch:row/tg_out_channels s<tg_active_batches s rows) by (apply wg_cover_ceil;assumption).
  assert (W:0<tg_out_w s) by nia.
  assert (H:pos/tg_out_w s<tg_out_h s) by (apply Nat.div_lt_upper_bound;nia).
  pose proof (Nat.mod_upper_bound pos (tg_out_w s) ltac:(lia)) as X.
  destruct (wc_spatial_slot_cover _ _ _ _ _ _ Geo Plane Batch H X) as [t [n [T [N [B [Y X']]]]]].
  exists t,n,(row mod tg_out_channels s). split;[exact T|]. split;[exact N|].
  split;[apply Nat.mod_upper_bound;lia|].
  unfold wc_slot_activeb,wc_slot_position;rewrite B,Y,X'.
  rewrite (proj2 (Nat.ltb_lt _ _) H),(proj2 (Nat.ltb_lt _ _) X).
  pose proof (Nat.div_mod row (tg_out_channels s) ltac:(lia)).
  pose proof (Nat.div_mod pos (tg_out_w s) ltac:(lia)). repeat split;nia.
Qed.

Lemma wc_store_slot s g rows tile half m oc row pos (value:nat->nat->Z) :
  m<64 -> oc<tg_out_channels s -> row<rows ->
  wc_slot_activeb s g tile (64*half+m)=true ->
  wc_slot_batch s g tile (64*half+m)*tg_out_channels s+oc=row ->
  wc_slot_position s g tile (64*half+m)=pos ->
  In (tg_output_index s row pos,value m oc) (wc_unit_outputs s g rows tile half value).
Proof.
  intros M C R Active Row P. unfold wc_unit_outputs.
  apply in_flat_map;exists m;split;[apply in_seq;lia|].
  apply in_flat_map;exists oc;split;[apply in_seq;lia|].
  rewrite Active,Row,P,(proj2 (Nat.ltb_lt _ _) R);simpl;auto.
Qed.

(** The quotient by the actual grid is the progress counter of this unit.
    The guard is on the channel row, so the proof also covers a partial
    final batch. Epilogues can change every value without changing a site. *)
Theorem wc_plan_publication_cover s g rows grid row pos :
  wc_geometry_validb g=true -> tg_out_plane s=tg_out_h s*tg_out_w s ->
  0<grid -> 0<tg_out_channels s -> row<rows -> pos<tg_out_plane s ->
  exists unit count, unit<2*grid /\
    let tile:=unit/2+count*grid in tile<wc_tiles s g rows /\
    forall value,exists word, In (tg_output_index s row pos,word)
      (wc_unit_outputs s g rows tile (unit mod 2) value).
Proof.
  intros Geo Plane G OC R P.
  destruct (wc_output_slot_owner _ _ _ _ _ Geo Plane OC R P) as [t [n [oc [T [N [C [A [B Pos]]]]]]]].
  set (half:=n/64). set (m:=n mod 64).
  assert (Half:half<2) by (unfold half;apply Nat.div_lt_upper_bound;lia).
  assert (M:m<64) by (unfold m;apply Nat.mod_upper_bound;lia).
  assert (Slot:64*half+m=n) by (symmetry; apply Nat.div_mod;lia).
  pose proof (Nat.mod_upper_bound t grid ltac:(lia)) as Block.
  destruct (wg_cover_digits 2 (t mod grid) half Half) as [U V].
  exists ((t mod grid)*2+half),(t/grid).
  split;[nia|]. cbv zeta;rewrite U,V.
  replace (t mod grid + t / grid * grid) with t by (pose proof (Nat.div_mod t grid ltac:(lia));nia).
  split;[exact T|]. intros value;exists (value m oc);eapply wc_store_slot;try eassumption;rewrite Slot;assumption.
Qed.
(** Flattening a sequence of promotion groups recovers the entire ordered
    instruction stream.  In particular, the last short group contributes
    exactly its remaining steps to the reduction. *)
Lemma wpi_group_prefix s n :
  flat_map (wsp_group_steps s) (seq 0 n) =
  seq 0 (Nat.min (n*wsp_group) (wg_steps (wsp_shape s))).
Proof.
  induction n as [|n IH];[reflexivity|]. rewrite seq_S,flat_map_app,IH.
  cbn [flat_map];rewrite app_nil_r. unfold wsp_group_steps.
  change (0+n) with n. set (limit:=wg_steps (wsp_shape s)).
  destruct (Compare_dec.le_dec (n*wsp_group) limit) as [Before|Past].
  - rewrite Nat.min_l by exact Before.
    replace (S n*wsp_group) with (n*wsp_group+wsp_group) by nia.
    replace (Nat.min (n*wsp_group+wsp_group) limit)
      with (n*wsp_group+Nat.min wsp_group (limit-wsp_group*n)) by lia.
    rewrite seq_app. replace (wsp_group*n) with (n*wsp_group) by nia. reflexivity.
  - rewrite Nat.min_r by lia. replace (limit-wsp_group*n) with 0 by nia.
    rewrite Nat.min_0_r. change (seq 0 limit ++ [] = seq 0 (Nat.min (S n*wsp_group) limit)).
    rewrite app_nil_r,Nat.min_r by nia;reflexivity.
Qed.

Theorem wpi_group_partition s :
  flat_map (wsp_group_steps s) (seq 0 (wsp_groups s)) = seq 0 (wg_steps (wsp_shape s)).
Proof.
  rewrite wpi_group_prefix. f_equal;apply Nat.min_r. unfold wsp_groups.
  set (limit:=wg_steps (wsp_shape s)). pose proof (Nat.div_mod (limit+wsp_group-1) wsp_group ltac:(unfold wsp_group;lia)).
  pose proof (Nat.mod_upper_bound (limit+wsp_group-1) wsp_group ltac:(unfold wsp_group;lia)).
  unfold wsp_group in *;lia.
Qed.
