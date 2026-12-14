(** Layout facts for the width-128 GEMM's clustered loads and bulk stores.
    The two weight loads use precisely the packed rank-3 FP32, 128-byte
    swizzled, in-bounds class of the existing h100@v0 multicast premise.
    The output map uses the existing non-swizzled rank-3 store model. *)
From Stdlib Require Import ZArith.ZArith Lia Bool.Bool.
From Kcert.Spec.target Require Import TmaMulticast TmaBulkStore.
From Kcert.Spec.machine Require Import WgmmaTf32Contraction.
From Kcert.Emit Require Import WgmmaWideGemmPrinter.

Open Scope Z_scope.
Definition ww_multicast_map pitch columns : mc_map :=
  {| mc_d0:=32;mc_d1:=pitch/32;mc_d2:=columns;mc_rows:=64 |}.
Definition ww_multicast_load base slot column chunk rank : mc_load :=
  {| mc_dst:=base+Z.of_nat (ww_raw0 false true+ww_raw_a false)+
      Z.of_nat (ww_raw_bytes false true true)*slot+8192*rank;
     mc_c:=0;mc_y:=chunk;mc_z:=column+64*rank;mc_mask:=3 |}.

Definition ww_multicast_ring : mc_ring :=
  {| mr_ctas:=2;mr_stages:=ww_raw_stages false;mr_local:=256;mr_remote:=8;
     mr_expected:=264;mr_cluster_sync:=true |}.
Lemma ww_multicast_ring_valid : mc_ring_validb ww_multicast_ring=true.
Proof. reflexivity. Qed.
Lemma ww_multicast_map_valid : forall pitch columns,32<=pitch -> 0<columns ->
  mc_map_validb (ww_multicast_map pitch columns)=true.
Proof.
  intros;unfold mc_map_validb,ww_multicast_map;cbn [mc_d0 mc_d1 mc_d2 mc_rows].
  repeat rewrite andb_true_iff.
  repeat split;try reflexivity;apply Z.ltb_lt.
  - apply Z.div_str_pos;lia.
  - assumption.
Qed.

Lemma ww_multicast_load_valid : forall pitch columns base slot column chunk rank,
  0<=base -> base mod 1024=0 -> 0<=slot<2 -> base+139264<=2^18 ->
  0<=column -> column+128<=columns -> 0<=chunk<pitch/32 -> 0<=rank<2 ->
  mc_load_validb (ww_multicast_map pitch columns) (ww_multicast_load base slot column chunk rank)=true.
Proof.
  intros pitch columns base slot column chunk rank B Align Slot Window Column Fits Chunk Rank.
  unfold mc_load_validb,mc_tx_bytes,ww_multicast_load,ww_multicast_map.
  cbn [mc_dst mc_c mc_y mc_z mc_mask mc_rows mc_d0 mc_d1 mc_d2].
  change (Z.of_nat (ww_raw0 false true+ww_raw_a false)) with 83968.
  change (Z.of_nat (ww_raw_bytes false true true)) with 36864.
  replace (base+83968+36864*slot+8192*rank) with (base+(82+36*slot+8*rank)*1024) by lia.
  rewrite Z.mod_add by lia;rewrite Align.
  repeat rewrite andb_true_iff.
  repeat split;try reflexivity;try (apply Z.ltb_lt;lia);apply Z.leb_le;lia.
Qed.

Lemma ww_multicast_source_index : forall pitch columns base slot column chunk rank row term,
  pitch mod 32=0 ->
  mc_element (ww_multicast_map pitch columns) (ww_multicast_load base slot column chunk rank) row term =
  (column+64*rank+row)*pitch+32*chunk+term.
Proof.
  intros pitch columns base slot column chunk rank row term Divisible.
  unfold mc_element,ww_multicast_map,ww_multicast_load;cbn [mc_d1 mc_d0 mc_z mc_y mc_c].
  pose proof (Z.div_mod pitch 32 ltac:(lia)) as Packed;rewrite Divisible in Packed.
  nia.
Qed.
Lemma ww_multicast_shared_index : forall base slot column chunk rank row term,
  mc_address (ww_multicast_load base slot column chunk rank) row term =
  wg_xor_swizzle 3 (base+83968+36864*slot+128*(64*rank+row)+4*term).
Proof.
  intros;unfold mc_address,ww_multicast_load;cbn [mc_dst].
  change (Z.of_nat (ww_raw0 false true+ww_raw_a false)) with 83968.
  change (Z.of_nat (ww_raw_bytes false true true)) with 36864.
  f_equal;lia.
Qed.

Theorem ww_multicast_half_words : forall device release pitch columns base slot column chunk rank tx words before landed read,
  h100_tma_multicast_conformance device release ->
  mc_map_validb (ww_multicast_map pitch columns)=true ->
  mc_load_validb (ww_multicast_map pitch columns) (ww_multicast_load base slot column chunk rank)=true ->
  pitch mod 32=0 ->
  device (ww_multicast_map pitch columns) (ww_multicast_load base slot column chunk rank) tx words before landed ->
  release ww_multicast_ring landed read ->
  forall k row term, (k<2)%nat -> 0<=row<64 -> 0<=term<32 ->
  tx k=8192 /\
  read k (wg_xor_swizzle 3 (base+83968+36864*slot+128*(64*rank+row)+4*term)) =
    words ((column+64*rank+row)*pitch+32*chunk+term).
Proof.
  intros device release pitch columns base slot column chunk rank tx words before landed read
    [Complete [Place [_ Read]]] Map Load Divisible Device Release k row term K Row Term.
  assert (Mask:mc_inb (ww_multicast_load base slot column chunk rank) k=true).
  { apply mc_inb_both;[reflexivity|exact K]. }
  split.
  - rewrite (Complete _ _ _ _ _ _ Map Load Device k),Mask;reflexivity.
  - rewrite <-ww_multicast_shared_index with (column:=column) (chunk:=chunk).
    rewrite (Read _ _ _ ww_multicast_ring_valid Release k _ K).
    rewrite (Place _ _ _ _ _ _ Map Load Device k Mask row term Row Term).
    f_equal;apply ww_multicast_source_index;exact Divisible.
Qed.

Open Scope nat_scope.
Definition ww_store_box columns rows first_col first_row : bulk_box :=
  {| bb_o0:=first_col;bb_o1:=first_row;bb_o2:=0;bb_d0:=128;bb_d1:=64;bb_d2:=1;
     bb_n0:=columns;bb_n1:=rows;bb_n2:=1 |}.
Definition ww_store_epoch columns rows first_col first_row words : bulk_epoch :=
  {| be_box:=ww_store_box columns rows first_col first_row;be_buffer:=words |}.

Lemma ww_bulk_output_word_active : forall columns rows first_col first_row words r c,
  first_row+r<rows -> first_col+c<columns -> r<64 -> c<128 ->
  bulk_epoch_value (ww_store_epoch columns rows first_col first_row words)
    ((first_row+r)*columns+(first_col+c))=Some (words (r*128+c)).
Proof.
  intros columns rows first_col first_row words r c RI CI Row Col.
  assert (Index:(first_row+r)*columns+(first_col+c)<columns*rows) by nia.
  unfold bulk_epoch_value,ww_store_epoch,ww_store_box;cbn [be_box be_buffer bb_o0 bb_o1 bb_o2 bb_d0 bb_d1 bb_d2 bb_n0 bb_n1 bb_n2].
  replace ((first_row+r)*columns+(first_col+c)) with (first_col+c+(first_row+r)*columns) by lia.
  rewrite Nat.Div0.mod_add,Nat.mod_small by exact CI.
  rewrite Nat.div_add,Nat.div_small by lia.
  rewrite Nat.add_0_l,Nat.mod_small by exact RI.
  rewrite Nat.div_small by nia.
  assert (InBounds:Nat.ltb (first_col+c+(first_row+r)*columns) (columns*rows*1)=true) by (apply Nat.ltb_lt;nia).
  rewrite InBounds.
  unfold bulk_inside.
  repeat rewrite Nat.sub_0_r.
  replace (first_col+c-first_col) with c by lia.
  replace (first_row+r-first_row) with r by lia.
  apply Nat.ltb_lt in Col,Row.
  rewrite Col,Row.
  assert (C:Nat.leb first_col (first_col+c)=true) by (apply Nat.leb_le;lia).
  assert (R:Nat.leb first_row (first_row+r)=true) by (apply Nat.leb_le;lia).
  rewrite C,R;cbn;f_equal;f_equal;lia.
Qed.

Lemma ww_bulk_output_word : forall columns rows first_col first_row words r c,
  first_row+64<=rows -> first_col+128<=columns -> r<64 -> c<128 ->
  bulk_epoch_value (ww_store_epoch columns rows first_col first_row words)
    ((first_row+r)*columns+(first_col+c))=Some (words (r*128+c)).
Proof. intros;apply ww_bulk_output_word_active;lia. Qed.

Lemma ww_bulk_output_word_clips : forall columns rows ep index,
  bb_n0 (be_box ep)=columns -> bb_n1 (be_box ep)=rows -> bb_n2 (be_box ep)=1 ->
  columns*rows<=index -> bulk_epoch_value ep index=None.
Proof.
  intros columns rows ep index C R N Inactive;unfold bulk_epoch_value.
  rewrite C,R,N,Nat.mul_1_r,(proj2 (Nat.ltb_ge _ _) Inactive);reflexivity.
Qed.

(** A physical cluster pair needs one weight tile and owns two distinct row
    blocks. The inverse gives coverage on complete pairs. *)
Definition ww_cluster_tile columns row col := 2*(row/2*columns+col)+row mod 2.
Definition ww_cluster_tile_row columns tile := 2*(tile/2/columns)+tile mod 2.
Definition ww_cluster_tile_col columns tile := tile/2 mod columns.

Lemma ww_cluster_coordinates_inverse : forall columns row col,
  col<columns ->
  ww_cluster_tile_row columns (ww_cluster_tile columns row col)=row /\
  ww_cluster_tile_col columns (ww_cluster_tile columns row col)=col.
Proof.
  intros columns row col Col.
  unfold ww_cluster_tile_row,ww_cluster_tile_col,ww_cluster_tile.
  replace (2*(row/2*columns+col)+row mod 2) with (row mod 2+(row/2*columns+col)*2) by lia.
  assert (Rank:row mod 2<2) by (apply Nat.mod_upper_bound;lia).
  rewrite (Nat.div_add (row mod 2) (row/2*columns+col) 2) by lia.
  rewrite (Nat.div_small (row mod 2) 2 Rank),Nat.add_0_l,Nat.Div0.mod_add.
  rewrite (Nat.mod_small _ _ Rank).
  replace (row/2*columns+col) with (col+(row/2)*columns) by lia.
  rewrite (Nat.div_add col (row/2) columns) by lia.
  rewrite (Nat.div_small col columns Col),Nat.add_0_l,Nat.Div0.mod_add.
  rewrite (Nat.mod_small col columns Col).
  pose proof (Nat.div_mod row 2 ltac:(lia));lia.
Qed.

Lemma ww_cluster_padding_covers_rows : forall row rows,
  row<rows -> row/128<2*((rows+255)/256).
Proof.
  intros row rows Active.
  pose proof (Nat.div_mod (rows+255) 256 ltac:(lia)).
  pose proof (Nat.mod_upper_bound (rows+255) 256 ltac:(lia)).
  pose proof (Nat.div_mod row 128 ltac:(lia));lia.
Qed.

Theorem ww_bulk_output_lands : forall device columns rows first_col first_row words initial final r c,
  h100_tma_bulk_store_conformance device ->
  device (ww_store_epoch columns rows first_col first_row words::nil)%list initial final ->
  first_row+64<=rows -> first_col+128<=columns -> r<64 -> c<128 ->
  final ((first_row+r)*columns+(first_col+c))=words (r*128+c).
Proof.
  intros device columns rows first_col first_row words initial final r c [Lands _] Device Rows Columns Row Col.
  eapply Lands;[exact Device|].
  unfold bulk_stored;cbn [List.fold_left].
  rewrite ww_bulk_output_word by assumption;reflexivity.
Qed.

(** The wide direct epilogue reuses each 64-by-128 buffer for the next
    slice. These epochs own consecutive, disjoint column intervals. *)
Definition ww_rne_slice_epoch columns rows first_col first_row slice words :=
  ww_store_epoch columns rows (first_col+128*slice) first_row
    (fun i=>words (i/128) (128*slice+i mod 128)).

Lemma ww_rne_slice_columns_disjoint : forall first a b c d,
  c<128 -> d<128 -> first+128*a+c=first+128*b+d -> a=b /\ c=d.
Proof. intros;lia. Qed.

Theorem ww_rne_slice_lands : forall device columns rows first_col first_row words initial final r c,
  h100_tma_bulk_store_conformance device ->
  device (ww_rne_slice_epoch columns rows first_col first_row (c/128) words::nil)%list initial final ->
  first_row+r<rows -> first_col+c<columns -> r<64 ->
  final ((first_row+r)*columns+first_col+c)=words r c.
Proof.
  intros device columns rows first_col first_row words initial final r c [Lands _] Run Rows Cols R.
  eapply Lands;[exact Run|].
  unfold bulk_stored,ww_rne_slice_epoch;cbn [List.fold_left].
  pose proof (Nat.div_mod c 128 ltac:(lia)) as Div.
  pose proof (Nat.mod_upper_bound c 128 ltac:(lia)) as Mod.
  replace ((first_row+r)*columns+first_col+c) with
    ((first_row+r)*columns+(first_col+128*(c/128)+c mod 128)) by lia.
  rewrite ww_bulk_output_word_active by lia.
  replace (r*128+c mod 128) with (c mod 128+r*128) by lia.
  rewrite Nat.div_add,(Nat.div_small _ _ Mod),Nat.Div0.mod_add,(Nat.mod_mod c 128) by lia.
  f_equal; f_equal; lia.
Qed.
