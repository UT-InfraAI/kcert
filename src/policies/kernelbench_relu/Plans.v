(** * Scalar tiled ownership for the ReLU experiment.
    These laws establish index coverage and unique output ownership.
    They are not a source-family or compiler acceptance certificate. *)
From Stdlib Require Import ZArith.ZArith Lia.
Open Scope Z_scope.

Definition relu_tile_width threads items := threads * items.
Definition relu_index threads items tile lane item :=
  tile * relu_tile_width threads items + item * threads + lane.
Definition relu_coordinates_valid threads items tile lane item :=
  0 < threads /\ 0 < items /\ 0 <= tile /\
  0 <= lane < threads /\ 0 <= item < items.

Lemma relu_tile_width_positive : forall threads items,
  0 < threads -> 0 < items -> 0 < relu_tile_width threads items.
Proof. unfold relu_tile_width; intros; nia. Qed.

Lemma relu_local_index_bounds : forall threads items lane item,
  0 < threads -> 0 < items -> 0 <= lane < threads -> 0 <= item < items ->
  0 <= item * threads + lane < relu_tile_width threads items.
Proof. unfold relu_tile_width; intros; nia. Qed.

Theorem relu_index_bounds : forall threads items tile lane item,
  relu_coordinates_valid threads items tile lane item ->
  tile * relu_tile_width threads items <= relu_index threads items tile lane item <
    (tile + 1) * relu_tile_width threads items.
Proof.
  intros threads items tile lane item [Ht [Hi [_ [Hl Hj]]]].
  pose proof (relu_local_index_bounds threads items lane item Ht Hi Hl Hj).
  unfold relu_index; nia.
Qed.

Theorem relu_index_unique : forall threads items tile lane item tile' lane' item',
  relu_coordinates_valid threads items tile lane item ->
  relu_coordinates_valid threads items tile' lane' item' ->
  relu_index threads items tile lane item = relu_index threads items tile' lane' item' ->
  tile = tile' /\ lane = lane' /\ item = item'.
Proof.
  intros threads items tile lane item tile' lane' item' H H' E.
  pose proof (relu_index_bounds _ _ _ _ _ H) as Hb.
  pose proof (relu_index_bounds _ _ _ _ _ H') as Hb'.
  destruct H as [Ht [Hi [Htile [Hl Hj]]]].
  destruct H' as [_ [_ [Htile' [Hl' Hj']]]].
  pose proof (relu_tile_width_positive threads items Ht Hi) as Hw.
  assert (Et:tile=tile') by nia; subst tile'.
  unfold relu_index in E.
  assert (Ej:item=item') by nia; subst item'.
  split; [reflexivity|]; split; [nia|reflexivity].
Qed.

Theorem relu_index_coverage : forall threads items index,
  0 < threads -> 0 < items -> 0 <= index ->
  exists tile lane item,
    relu_coordinates_valid threads items tile lane item /\
    relu_index threads items tile lane item = index.
Proof.
  intros threads items index Ht Hi Hindex.
  pose proof (Z.mod_pos_bound index threads Ht) as Hl.
  assert (Hq:0<=index/threads) by (apply Z.div_pos;lia).
  pose proof (Z.mod_pos_bound (index/threads) items Hi) as Hj.
  assert (Htile:0<=(index/threads)/items) by (apply Z.div_pos;lia).
  pose proof (Z.div_mod index threads ltac:(lia)) as E1.
  pose proof (Z.div_mod (index/threads) items ltac:(lia)) as E2.
  exists ((index/threads)/items),(index mod threads),((index/threads) mod items).
  split; [unfold relu_coordinates_valid;tauto|].
  unfold relu_index,relu_tile_width;nia.
Qed.

Definition relu_grid_tile grid block iteration := iteration * grid + block.

Theorem relu_grid_tile_unique : forall grid block iteration block' iteration',
  0 < grid -> 0 <= block < grid -> 0 <= block' < grid ->
  relu_grid_tile grid block iteration=relu_grid_tile grid block' iteration' ->
  block=block' /\ iteration=iteration'.
Proof.
  unfold relu_grid_tile;intros.
  assert (E:iteration=iteration') by nia;subst iteration'.
  split;[nia|reflexivity].
Qed.

Theorem relu_grid_tile_coverage : forall grid tile,
  0 < grid -> 0 <= tile ->
  exists block iteration,0<=block<grid /\ 0<=iteration /\
    relu_grid_tile grid block iteration=tile.
Proof.
  intros grid tile Hg Htile.
  exists (tile mod grid),(tile/grid).
  split;[apply Z.mod_pos_bound;exact Hg|].
  split;[apply Z.div_pos;lia|].
  unfold relu_grid_tile;pose proof (Z.div_mod tile grid ltac:(lia));nia.
Qed.

Theorem relu_output_byte_disjoint : forall i j a b,
  i<>j -> 0<=a<4 -> 0<=b<4 -> 4*i+a<>4*j+b.
Proof. intros;lia. Qed.

Definition relu_grid_index threads items grid block iteration lane item :=
  relu_index threads items (relu_grid_tile grid block iteration) lane item.

Theorem relu_grid_index_unique : forall threads items grid block iteration lane item
    block' iteration' lane' item',
  0<grid -> 0<=block<grid -> 0<=block'<grid ->
  relu_coordinates_valid threads items (relu_grid_tile grid block iteration) lane item ->
  relu_coordinates_valid threads items (relu_grid_tile grid block' iteration') lane' item' ->
  relu_grid_index threads items grid block iteration lane item=
    relu_grid_index threads items grid block' iteration' lane' item' ->
  block=block' /\ iteration=iteration' /\ lane=lane' /\ item=item'.
Proof.
  intros threads items grid block iteration lane item block' iteration' lane' item'
    Hg Hb Hb' Hc Hc' E.
  destruct (relu_index_unique _ _ _ _ _ _ _ _ Hc Hc' E) as [Et [El Ei]].
  destruct (relu_grid_tile_unique _ _ _ _ _ Hg Hb Hb' Et) as [Eb Er].
  tauto.
Qed.

Theorem relu_guarded_grid_coverage : forall threads items grid count index,
  0<threads -> 0<items -> 0<grid -> 0<=index<count ->
  exists block iteration lane item,
    0<=block<grid /\ 0<=iteration /\
    relu_coordinates_valid threads items (relu_grid_tile grid block iteration) lane item /\
    relu_grid_index threads items grid block iteration lane item=index /\
    relu_grid_index threads items grid block iteration lane item<count.
Proof.
  intros threads items grid count index Ht Hi Hg [Hindex Hcount].
  destruct (relu_index_coverage threads items index Ht Hi Hindex) as [tile [lane [item [Hc E]]]].
  destruct Hc as [Htc [Hic [Htile [Hl Hj]]]].
  destruct (relu_grid_tile_coverage grid tile Hg Htile) as [block [iteration [Hb [Hr Eg]]]].
  exists block,iteration,lane,item;rewrite Eg.
  unfold relu_grid_index;rewrite Eg,E.
  unfold relu_coordinates_valid;tauto.
Qed.

Theorem relu_guarded_byte_bounds : forall count index byte,
  0<=index<count -> 0<=byte<4 -> 0<=4*index+byte<4*count.
Proof. intros;lia. Qed.
