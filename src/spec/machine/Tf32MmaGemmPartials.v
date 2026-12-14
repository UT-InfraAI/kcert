(** * Declared fold order of the GroupNorm moment partials of the single-pass TF32 GEMM epilogue (#1343).

    A row's published words are split into groups of [W] consecutive columns ([W] in 16, 32, 64). The partials of
    a group are the shifted moments [(Σd, Σd²)] with [d = v(c) - v(0)] (the shift is the group's first word), each
    operation a strict Binary32 one (nearest even), in this order:

    - lane [t < 4] of a quad folds the columns [8*j + 2*t + e] of the group ([j < W/8], [e < 2]) in increasing order
      from [(+0, +0)]: [a := a + d], [b := b + d*d];
    - the four lane pairs are combined as [(f0 + f1) + (f2 + f3)], componentwise.

    This is the order of the tensor-core kernel: lane [t] of the quad that holds a row owns exactly those columns of
    every n8 tile, and the two XOR butterflies (distance 1, then 2) leave [(f0 + f1) + (f2 + f3)] in lane 0. Addition
    is the only operation applied across lanes. [tgp_lane_columns_partition] states that the lanes cover every column
    of the group exactly once. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingCompute.
From Kcert.Spec.machine Require Import OrderedTileGemm.
Import ListNotations.
Open Scope nat_scope.

(** The admitted group widths: a group lies inside one warp's 64 columns. *)
Definition tgp_widthb (W:nat) := Nat.eqb W 16 || Nat.eqb W 32 || Nat.eqb W 64.

(** The columns of lane [t], in fold order. *)
Definition tgp_lane_columns (W t:nat) : list nat :=
  flat_map (fun j=>[8*j+2*t;8*j+2*t+1]) (seq 0 (W/8)).

Definition tgp_add := gt_binary_word ComputeAdd.
Definition tgp_sub := gt_binary_word ComputeSubtract.
Definition tgp_mul := gt_binary_word ComputeMultiply.

(** One fold step on [(a, b)] with the word [w] and the shift [s]. *)
Definition tgp_step (s:Z) (acc:Z*Z) (w:Z) : Z*Z :=
  let d:=tgp_sub w s in (tgp_add (fst acc) d,tgp_add (snd acc) (tgp_mul d d)).
Definition tgp_pair_add (x y:Z*Z) : Z*Z := (tgp_add (fst x) (fst y),tgp_add (snd x) (snd y)).

(** The fold of lane [t] over the words [v] of a group ([v c] is the word of column [c] of the group). *)
Definition tgp_lane (W:nat) (v:nat->Z) (t:nat) : Z*Z :=
  fold_left (fun acc c=>tgp_step (v 0) acc (v c)) (tgp_lane_columns W t) (0%Z,0%Z).

(** The partials of a group: [(Σd, Σd²)]. *)
Definition tgp_moments (W:nat) (v:nat->Z) : Z*Z :=
  tgp_pair_add (tgp_pair_add (tgp_lane W v 0) (tgp_lane W v 1)) (tgp_pair_add (tgp_lane W v 2) (tgp_lane W v 3)).

(** The partials of group [g] of row [r] of a published output [out] (row pitch [N]). *)
Definition tgp_row_group_moments (W N:nat) (out:nat->Z) (r g:nat) : Z*Z :=
  tgp_moments W (fun c=>out (r*N+g*W+c)).

(** ** The lanes cover the group *)
Definition tgp_lanes (W:nat) := flat_map (tgp_lane_columns W) (seq 0 4).
Definition tgp_partitionb (W:nat) :=
  Nat.eqb (List.length (tgp_lanes W)) W &&
  forallb (fun c=>Nat.eqb (count_occ Nat.eq_dec (tgp_lanes W) c) 1) (seq 0 W).

Theorem tgp_lane_columns_partition : forall W,tgp_widthb W=true ->
  List.length (tgp_lanes W)=W /\ forall c,c<W -> count_occ Nat.eq_dec (tgp_lanes W) c=1.
Proof.
  intros W Width.
  assert (Check:tgp_partitionb W=true).
  { unfold tgp_widthb in Width;repeat rewrite Bool.orb_true_iff in Width.
    destruct Width as [[E|E]|E];apply Nat.eqb_eq in E;subst W;vm_compute;reflexivity. }
  unfold tgp_partitionb in Check;apply Bool.andb_true_iff in Check as [Length Each].
  split;[exact (proj1 (Nat.eqb_eq _ _) Length)|].
  intros c Below;rewrite forallb_forall in Each.
  apply Nat.eqb_eq,Each,in_seq;lia.
Qed.

(** Every lane column lies inside the group, and lane [t]'s columns are those of the tensor-core lane [t]: column
    [8*j + 2*t + e] of n8 tile [j]. *)
Theorem tgp_lane_columns_spec : forall W t c,
  In c (tgp_lane_columns W t) <-> exists j e,j<W/8 /\ e<2 /\ c=8*j+2*t+e.
Proof.
  intros W t c;unfold tgp_lane_columns;rewrite in_flat_map;split.
  - intros [j [Range Member]];apply in_seq in Range.
    destruct Member as [<-|[<-|[]]];[exists j,0|exists j,1];repeat split;lia.
  - intros [j [e [J [E ->]]]];exists j;split;[apply in_seq;lia|].
    destruct e as [|[|]];[left;lia|right;left;lia|lia].
Qed.

(** ** The partial words of a published output

    The kernel's P (row capacity [rows], [G = N/W] groups per row) holds, at word [2*(r*G + g) + e] of an active row
    [r < rows], component [e] of [tgp_row_group_moments W N out r g] over the published words [out] of C:
    [Σd] at [e = 0], [Σd²] at [e = 1]. [tgp_partials_word] is that word as a function of its index. *)
Definition tgp_partials_word (W N:nat) (out:nat->Z) (index:nat) : Z :=
  let G:=N/W in
  let m:=tgp_row_group_moments W N out (index/(2*G)) ((index mod (2*G))/2) in
  if Nat.even index then fst m else snd m.

(** The words of P that a run over [rows] active rows writes: the first [2*rows*G]. *)
Definition tgp_partials_extent (W N rows:nat) := 2*rows*(N/W).

Lemma tgp_partials_word_index : forall W N out r g,0<N/W -> g<N/W ->
  tgp_partials_word W N out (2*(r*(N/W)+g))=fst (tgp_row_group_moments W N out r g) /\
  tgp_partials_word W N out (2*(r*(N/W)+g)+1)=snd (tgp_row_group_moments W N out r g).
Proof.
  intros W N out r g Positive Group;unfold tgp_partials_word.
  set (G:=N/W) in *.
  assert (Q:forall e,e<2 -> (2*(r*G+g)+e)/(2*G)=r /\ ((2*(r*G+g)+e) mod (2*G))/2=g).
  { intros e E.
    assert (Div:(2*(r*G+g)+e)/(2*G)=r) by (symmetry;apply (Nat.div_unique _ _ r (2*g+e));lia).
    assert (Mod:(2*(r*G+g)+e) mod (2*G)=2*g+e) by (symmetry;apply (Nat.mod_unique _ _ r (2*g+e));lia).
    split;[exact Div|rewrite Mod;symmetry;apply (Nat.div_unique _ _ g e);lia]. }
  destruct (Q 0 ltac:(lia)) as [D0 M0];destruct (Q 1 ltac:(lia)) as [D1 M1].
  rewrite Nat.add_0_r in D0,M0.
  rewrite D0,M0,D1,M1.
  rewrite Nat.even_add,!Nat.even_mul;cbn;split;reflexivity.
Qed.
