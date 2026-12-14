(** A fused phase-order row assigns slot p*lanes+j to lane j of phase p.
    The warp-row source tree combines the lower slot on the left with
    its partner on the right, at offsets slots/2, slots/4, ..., 1. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith Lia.
From Kcert.Spec.machine Require Import OrderedWarpRow.
From Kcert.Spec.numerics Require Import PolicyOperations.
From Kcert.Analyses.warprow Require Import WarpRowTree.
From Kcert.Analyses.numerics Require Import PhaseTailFold.
Open Scope nat_scope.

(** The checker admits this root only when the slot count is exactly
    2^levels. A singleton has no additions after the partial fold. *)
Definition pt_tree_sum planes lanes steps term :=
  warp_row_root (Nat.log2 (planes*lanes)) policy_add (pt_partial lanes steps term).

Definition pt_tree_check planes lanes steps term (partials:list Z) total :=
  let slots := planes*lanes in
  let levels := Nat.log2 slots in
  Nat.eqb slots (2^levels) &&
  (if list_eq_dec Z.eq_dec partials (map (pt_replay_slot lanes steps term) (seq 0 slots))
   then Z.eqb total (warp_row_root levels policy_add (fun i => nth i partials 0%Z))
   else false).

(** A live node only depends on leaves in the declared slot range. *)
Lemma pt_tree_node_ext : forall levels (op:Z->Z->Z) f g,
  (forall i, i<2^levels -> f i=g i) ->
  forall level j, level<=levels -> j<2^(levels-level) ->
  warp_row_node_value levels op f level j=warp_row_node_value levels op g level j.
Proof.
  intros levels op f g Leaves level. induction level as [|k IH]; intros j Level J.
  - apply Leaves. now rewrite Nat.sub_0_r in J.
  - cbn [warp_row_node_value]. unfold warp_row_offset.
    assert (Width: 2^(levels-k) = 2 * 2^(levels-S k)).
    { replace (levels-k) with (S (levels-S k)) by lia. apply Nat.pow_succ_r'. }
    f_equal; apply IH; lia.
Qed.

Theorem pt_tree_check_spec : forall planes lanes steps term partials total,
  pt_tree_check planes lanes steps term partials total=true <->
  planes*lanes=2^(Nat.log2 (planes*lanes)) /\
  partials=pt_partials planes lanes steps term /\ total=pt_tree_sum planes lanes steps term.
Proof.
  intros. unfold pt_tree_check. rewrite andb_true_iff, Nat.eqb_eq.
  assert (Expected: map (pt_replay_slot lanes steps term) (seq 0 (planes*lanes)) =
                    pt_partials planes lanes steps term).
  { apply map_ext. apply pt_replay_slot_exact. }
  rewrite Expected. destruct (list_eq_dec _ _ _) as [->|Different]; [|intuition discriminate].
  rewrite Z.eqb_eq. set (slots:=planes*lanes) in *.
  assert (Root: slots=2^Nat.log2 slots ->
    warp_row_root (Nat.log2 slots) policy_add
      (fun i=>nth i (pt_partials planes lanes steps term) 0%Z)=pt_tree_sum planes lanes steps term).
  { intro Width. unfold pt_tree_sum, warp_row_root. fold slots.
    apply pt_tree_node_ext; [|lia|rewrite Nat.sub_diag; cbn; lia].
    intros i Bound. rewrite <-Width in Bound. unfold pt_partials. fold slots.
    rewrite nth_indep with (d':=pt_partial lanes steps term 0) by
      (rewrite length_map, length_seq; exact Bound).
    rewrite map_nth, seq_nth by exact Bound. reflexivity. }
  split.
  - intros [Width Word]. rewrite (Root Width) in Word. auto.
  - intros [Width [_ Word]]. rewrite (Root Width). auto.
Qed.

Theorem pt_tree_check_sound : forall planes lanes steps term partials total,
  pt_tree_check planes lanes steps term partials total=true ->
  planes*lanes=2^(Nat.log2 (planes*lanes)) /\
  partials=pt_partials planes lanes steps term /\ total=pt_tree_sum planes lanes steps term.
Proof. intros. now apply pt_tree_check_spec. Qed.
