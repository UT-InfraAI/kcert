(** Oriented XOR trees within a row segment. Every lane of the segment holds,
    after each level, the source node of its residue; after the last level
    every lane holds the source root. The relation is structural, so it holds
    for every binary operation: neither associativity nor commutativity is
    used. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.machine Require Import OrderedWarpRow.
Import ListNotations.
Open Scope nat_scope.

(** Source node [j] after [level] levels of [node[j] = op(node[j], node[j+h])]
    with [h = 2^(levels-1)], ..., 1. *)
Fixpoint warp_row_node_value levels (operation:Z->Z->Z) (leaves:nat->Z) level j : Z :=
 match level with
 | O=>leaves j
 | S earlier=>operation(warp_row_node_value levels operation leaves earlier j)
   (warp_row_node_value levels operation leaves earlier(j+warp_row_offset levels earlier)) end.
Definition warp_row_lane_value levels operation leaves level lane :=
 warp_row_node_value levels operation leaves level(lane mod Nat.pow 2(levels-level)).
Definition warp_row_root levels operation leaves := warp_row_node_value levels operation leaves levels 0.

(** Segment arithmetic, checked for every admitted width. *)
Definition warp_row_pair_factsb levels level lane :=
 let modulus:=Nat.pow 2(levels-level) in let half:=warp_row_offset levels level in
 let residue:=lane mod modulus in let peer:=warp_row_peer levels level lane in
 Nat.ltb peer(warp_row_width levels)&&Nat.eqb(Nat.pow 2(levels-S level))half&&
 (if warp_row_high levels level lane then
   Nat.leb half residue&&Nat.eqb(peer mod modulus)(residue-half)&&Nat.eqb(lane mod half)(residue-half)
  else Nat.ltb residue half&&Nat.eqb(peer mod modulus)(residue+half)&&Nat.eqb(lane mod half)residue).
Definition warp_row_pairs_checkb :=
 forallb(fun levels=>forallb(fun level=>forallb(fun lane=>warp_row_pair_factsb levels level lane)
  (seq 0(warp_row_width levels)))(seq 0 levels))(seq 0 6).
Lemma warp_row_pairs_checked:warp_row_pairs_checkb=true.
Proof. vm_compute;reflexivity. Qed.
Lemma warp_row_pair_facts:forall levels level lane,levels<=5->level<levels->lane<warp_row_width levels->
 warp_row_pair_factsb levels level lane=true.
Proof.
 intros levels level lane Levels Level Lane;pose proof warp_row_pairs_checked as Checked.
 unfold warp_row_pairs_checkb in Checked.
 apply forallb_forall with(x:=levels)in Checked;[|apply in_seq;lia].
 apply forallb_forall with(x:=level)in Checked;[|apply in_seq;lia].
 apply forallb_forall with(x:=lane)in Checked;[exact Checked|apply in_seq;lia].
Qed.
(** [warp_group_peer_in_segment]: an exchange partner is another lane of the same row. *)
Theorem warp_row_peer_in_segment:forall levels level lane,levels<=5->level<levels->lane<warp_row_width levels->
 warp_row_peer levels level lane<warp_row_width levels.
Proof.
 intros levels level lane Levels Level Lane;pose proof(warp_row_pair_facts _ _ _ Levels Level Lane)as Facts.
 unfold warp_row_pair_factsb in Facts;repeat rewrite Bool.andb_true_iff in Facts.
 destruct Facts as[[Peer _]_];apply Nat.ltb_lt;exact Peer.
Qed.
(** One oriented exchange advances every lane's value by one source level. *)
Theorem warp_row_combine_level:forall levels operation leaves level lane,levels<=5->level<levels->lane<warp_row_width levels->
 warp_row_combine operation levels level lane(warp_row_lane_value levels operation leaves level lane)
  (warp_row_lane_value levels operation leaves level(warp_row_peer levels level lane))=
 warp_row_lane_value levels operation leaves(S level)lane.
Proof.
 intros levels operation leaves level lane Levels Level Lane.
 pose proof(warp_row_pair_facts _ _ _ Levels Level Lane)as Facts.
 unfold warp_row_pair_factsb in Facts;repeat rewrite Bool.andb_true_iff in Facts.
 destruct Facts as[[_ Half]Oriented];apply Nat.eqb_eq in Half.
 unfold warp_row_combine,warp_row_lane_value;rewrite Half;cbn[warp_row_node_value].
 destruct(warp_row_high levels level lane);repeat rewrite Bool.andb_true_iff in Oriented;
 destruct Oriented as[[Bound Peer]Residue];apply Nat.eqb_eq in Peer,Residue;rewrite Peer,Residue.
 - apply Nat.leb_le in Bound;replace(lane mod 2^(levels-level)-warp_row_offset levels level+warp_row_offset levels level)
    with(lane mod 2^(levels-level))by lia;reflexivity.
 - reflexivity.
Qed.
(** [warp_row_oriented_tree_all_lanes]: after every level, each lane holds the root. *)
Theorem warp_row_all_lanes_root:forall levels operation leaves lane,
 warp_row_lane_value levels operation leaves levels lane=warp_row_root levels operation leaves.
Proof. intros;unfold warp_row_lane_value,warp_row_root;rewrite Nat.sub_diag;cbn[Nat.pow];rewrite Nat.mod_1_r;reflexivity. Qed.
Lemma warp_row_lane_value_initial:forall levels operation leaves lane,lane<warp_row_width levels->
 warp_row_lane_value levels operation leaves 0 lane=leaves lane.
Proof.
 intros levels operation leaves lane Lane;unfold warp_row_lane_value;rewrite Nat.sub_0_r,Nat.mod_small by exact Lane;reflexivity.
Qed.
