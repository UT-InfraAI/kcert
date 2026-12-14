(** Four adjacent source lanes per physical lane in an eight-lane subgroup.
    The packing leaves the oriented source tree unchanged. *)
From Stdlib Require Import Arith.PeanoNat Lia ZArith.ZArith.
From Kcert.Spec.machine Require Import OrderedWarpRow.

Local Open Scope nat_scope.

Definition pg32_lane physical slot := 4 * physical + slot.
Definition pg32_step operation levels level (read:nat->Z) lane :=
  warp_row_combine operation levels level lane (read lane)
    (read (warp_row_peer levels level lane)).

Definition pg32_reference operation (read:nat->Z) :=
  pg32_step operation 5 4 (pg32_step operation 5 3 (pg32_step operation 5 2
    (pg32_step operation 5 1 (pg32_step operation 5 0 read)))).

Definition pg32_high operation level (read:nat->nat->Z) physical slot :=
  pg32_step operation 3 level (fun lane=>read lane slot) physical.

Definition pg32_three_exchanges operation (read:nat->Z) :=
  pg32_high operation 2 (pg32_high operation 1 (pg32_high operation 0
    (fun physical slot=>read (pg32_lane physical slot)))).

Definition pg32_reduce operation (read:nat->Z) physical :=
  let words:=pg32_three_exchanges operation read physical in
  operation (operation (words 0) (words 2)) (operation (words 1) (words 3)).

Local Ltac pg32_enumerate number count :=
  lazymatch count with
  | O=>lia
  | S ?rest=>let remainder:=fresh "remainder" in
    destruct number as [|remainder];[idtac|pg32_enumerate remainder rest]
  end.

Theorem pg32_packed_tree_exact : forall operation (read:nat->Z) physical slot,
  physical<8 -> slot<4 ->
  pg32_reduce operation read physical = pg32_reference operation read (pg32_lane physical slot).
Proof.
  intros operation read physical slot Physical Slot.
  pg32_enumerate physical constr:(8);pg32_enumerate slot constr:(4);reflexivity.
Qed.

Lemma pg32_shuffle_stays_in_subgroup : forall subgroup physical level,
  subgroup<4 -> physical<8 -> level<3 ->
  Nat.lxor (8*subgroup+physical) (warp_row_offset 3 level) =
    8*subgroup+warp_row_peer 3 level physical.
Proof.
  intros subgroup physical level Group Physical Level.
  pg32_enumerate subgroup constr:(4);pg32_enumerate physical constr:(8);
    pg32_enumerate level constr:(3);reflexivity.
Qed.

Lemma pg32_active_cta_uniform : forall rows block subgroup,
  subgroup<16 -> (16*block+subgroup<256*rows <-> block<16*rows).
Proof. intros;lia. Qed.

Lemma pg32_quad_covers_lanes : forall lane,
  lane<32 -> exists physical slot, physical<8 /\ slot<4 /\ lane=pg32_lane physical slot.
Proof.
  intros lane Bound. exists (lane/4),(lane mod 4).
  split;[apply Nat.Div0.div_lt_upper_bound;lia|].
  split;[apply Nat.mod_upper_bound;lia|]. apply Nat.div_mod;lia.
Qed.

Definition pg32_word group physical slot := 32 * group + pg32_lane physical slot.

Lemma pg32_distinct_owners : forall a b p q r s,
  p<8 -> q<8 -> r<4 -> s<4 ->
  pg32_word a p r = pg32_word b q s -> a=b /\ p=q /\ r=s.
Proof. unfold pg32_word,pg32_lane;intros;lia. Qed.

Lemma pg32_quad_bounds : forall groups group physical slot,
  group<groups -> physical<8 -> slot<4 ->
  pg32_word group physical slot < 32 * groups /\
  pg32_word group physical slot = pg32_word group physical 0 + slot /\
  exists quad, pg32_word group physical 0=4*quad.
Proof.
  unfold pg32_word,pg32_lane;intros. repeat split;try lia.
  exists (8*group+physical);lia.
Qed.

Lemma pg32_channel_quad : forall group physical slot,
  physical<8 -> slot<4 ->
  pg32_word group physical slot mod (32*256)=pg32_word (group mod 256) physical slot.
Proof.
  intros group physical slot Physical Slot.
  assert (Bound:group mod 256<256) by (apply Nat.mod_upper_bound;lia).
  assert (Divide:group=256*(group/256)+(group mod 256)) by (apply Nat.div_mod;lia).
  replace (pg32_word group physical slot) with
    (pg32_word (group mod 256) physical slot + (group/256)*(32*256)).
  - rewrite Nat.Div0.mod_add. apply Nat.mod_small.
    unfold pg32_word,pg32_lane. change (32*(group mod 256)+(4*physical+slot)<32*256). lia.
  - unfold pg32_word,pg32_lane. lia.
Qed.
