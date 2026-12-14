(** * Exact one-dimensional grid-stride iteration ownership.
    These arithmetic laws do not assert collective admission or refinement. *)
From Stdlib Require Import ZArith.ZArith Lia.
Open Scope Z_scope.

Definition grid_stride grid block := grid * block.
Definition grid_stride_start block block_id thread_id := block_id * block + thread_id.
Definition grid_stride_iteration stride owner round index : Prop :=
  0 <= owner < stride /\ 0 <= round /\ index = owner + round * stride.

Theorem grid_stride_positive : forall grid block,
  0 < grid -> 0 < block -> 0 < grid_stride grid block.
Proof. unfold grid_stride;intros;nia. Qed.

Theorem grid_stride_start_range : forall grid block block_id thread_id,
  0 < grid -> 0 < block -> 0 <= block_id < grid -> 0 <= thread_id < block ->
  0 <= grid_stride_start block block_id thread_id < grid_stride grid block.
Proof. unfold grid_stride_start,grid_stride;intros;nia. Qed.

Theorem grid_stride_start_unique : forall block first_block first_thread second_block second_thread,
  0 < block -> 0 <= first_thread < block -> 0 <= second_thread < block ->
  grid_stride_start block first_block first_thread = grid_stride_start block second_block second_thread ->
  first_block = second_block /\ first_thread = second_thread.
Proof.
  unfold grid_stride_start;intros block first_block first_thread second_block second_thread Hb Hf Hs E.
  assert (Ef:(first_block * block + first_thread) / block = first_block).
  { rewrite Z.div_add_l by lia;rewrite Z.div_small by lia;lia. }
  assert (Es:(second_block * block + second_thread) / block = second_block).
  { rewrite Z.div_add_l by lia;rewrite Z.div_small by lia;lia. }
  rewrite E,Es in Ef;subst;split;[reflexivity|nia].
Qed.

Theorem grid_stride_iteration_coverage : forall stride index,
  0 < stride -> 0 <= index ->
  grid_stride_iteration stride (index mod stride) (index / stride) index.
Proof.
  intros stride index Hstride Hindex;unfold grid_stride_iteration.
  split;[apply Z.mod_pos_bound;exact Hstride|];split.
  - apply Z.div_pos;lia.
  - pose proof (Z.div_mod index stride ltac:(lia));nia.
Qed.

Theorem grid_stride_iteration_unique : forall stride first_owner first_round second_owner second_round index,
  0 < stride -> grid_stride_iteration stride first_owner first_round index ->
  grid_stride_iteration stride second_owner second_round index ->
  first_owner = second_owner /\ first_round = second_round.
Proof.
  unfold grid_stride_iteration;intros stride first_owner first_round second_owner second_round index Hp [Hf [Hk Ef]] [Hs [Hl Es]].
  assert (Efirst:index / stride = first_round).
  { rewrite Ef,Z.add_comm,Z.div_add_l by lia;rewrite Z.div_small by lia;lia. }
  assert (Esecond:index / stride = second_round).
  { rewrite Es,Z.add_comm,Z.div_add_l by lia;rewrite Z.div_small by lia;lia. }
  split;nia.
Qed.

Theorem grid_stride_distinct_owners : forall stride first_owner first_round second_owner second_round first_index second_index,
  0 < stride -> grid_stride_iteration stride first_owner first_round first_index ->
  grid_stride_iteration stride second_owner second_round second_index ->
  first_owner <> second_owner -> first_index <> second_index.
Proof.
  intros stride first_owner first_round second_owner second_round first_index second_index Hp Hfirst Hsecond Howners Eindices.
  subst second_index;destruct (grid_stride_iteration_unique _ _ _ _ _ _ Hp Hfirst Hsecond);contradiction.
Qed.

Theorem grid_stride_physical_coverage : forall grid block index,
  0 < grid -> 0 < block -> 0 <= index ->
  exists block_id thread_id round,
    0 <= block_id < grid /\ 0 <= thread_id < block /\ 0 <= round /\
    index = grid_stride_start block block_id thread_id + round * grid_stride grid block.
Proof.
  intros grid block index Hg Hb Hi.
  pose (owner := index mod grid_stride grid block).
  pose proof (grid_stride_positive _ _ Hg Hb) as Hp.
  pose proof (Z.mod_pos_bound index (grid_stride grid block) Hp) as Ho;fold owner in Ho.
  exists (owner / block),(owner mod block),(index / grid_stride grid block).
  split.
  - split;[apply Z.div_pos;lia|];apply Z.div_lt_upper_bound;unfold grid_stride in Ho;nia.
  - split;[apply Z.mod_pos_bound;exact Hb|];split;[apply Z.div_pos;lia|].
    unfold grid_stride_start.
    pose proof (Z.div_mod owner block ltac:(lia)) as Eowner.
    pose proof (Z.div_mod index (grid_stride grid block) ltac:(lia)) as Eindex;fold owner in Eindex;nia.
Qed.

Theorem grid_stride_physical_unique : forall grid block b1 t1 k1 b2 t2 k2 index,
  0 < grid -> 0 < block ->
  0 <= b1 < grid -> 0 <= t1 < block -> 0 <= k1 ->
  0 <= b2 < grid -> 0 <= t2 < block -> 0 <= k2 ->
  index = grid_stride_start block b1 t1 + k1 * grid_stride grid block ->
  index = grid_stride_start block b2 t2 + k2 * grid_stride grid block ->
  b1 = b2 /\ t1 = t2 /\ k1 = k2.
Proof.
  intros grid block b1 t1 k1 b2 t2 k2 index Hg Hb Hb1 Ht1 Hk1 Hb2 Ht2 Hk2 E1 E2.
  destruct (grid_stride_iteration_unique (grid_stride grid block)
    (grid_stride_start block b1 t1) k1 (grid_stride_start block b2 t2) k2 index
    (grid_stride_positive _ _ Hg Hb)
    (conj (grid_stride_start_range _ _ _ _ Hg Hb Hb1 Ht1) (conj Hk1 E1))
    (conj (grid_stride_start_range _ _ _ _ Hg Hb Hb2 Ht2) (conj Hk2 E2))) as [Eowner Ek].
  destruct (grid_stride_start_unique _ _ _ _ _ Hb Ht1 Ht2 Eowner) as [Eb Et];auto.
Qed.

Theorem grid_stride_inactive_owner : forall stride owner round index upper,
  0 < stride -> grid_stride_iteration stride owner round index -> upper <= owner -> ~ index < upper.
Proof. unfold grid_stride_iteration;intros;nia. Qed.

Theorem grid_stride_empty_loop : forall stride owner round index,
  0 < stride -> grid_stride_iteration stride owner round index -> ~ index < 0.
Proof. unfold grid_stride_iteration;intros;nia. Qed.

Theorem grid_stride_active_update_bound : forall stride owner round index upper maximum,
  0 < stride -> grid_stride_iteration stride owner round index -> index < upper ->
  upper + stride <= maximum -> 0 <= index + stride < maximum.
Proof. unfold grid_stride_iteration;intros;nia. Qed.

Theorem grid_stride_partial_final : forall stride owner round index upper,
  0 < stride -> grid_stride_iteration stride owner round index -> index < upper -> upper <= index + stride ->
  0 <= index < upper /\ upper <= index + stride < upper + stride.
Proof. unfold grid_stride_iteration;intros;nia. Qed.
