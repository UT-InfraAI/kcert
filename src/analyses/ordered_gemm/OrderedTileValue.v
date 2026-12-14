(** The register carry of the ordered tiled GEMM machine (#252) is the
    source's declared chain: its K windows consume exactly the live positions
    [0 .. kact-1] in increasing order and never a staged [+0]. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Arith.Arith Lia ZArith.ZArith.
From Kcert.Spec.machine Require Import OrderedTileGemm.
Import ListNotations.
Open Scope nat_scope.

Lemma gt_fold_ext : forall (A B:Type) (f g:A->B->A) l a,(forall a b,In b l -> f a b=g a b) -> fold_left f l a=fold_left g l a.
Proof.
  intros A B f g l;induction l as [|h l IH];intros a Same;cbn;[reflexivity|].
  rewrite Same by (left;reflexivity);apply IH;intros;apply Same;right;assumption.
Qed.

Lemma gt_fold_map : forall (A B C:Type) (f:A->B->A) (g:C->B) l a,
  fold_left f (map g l) a=fold_left (fun acc x=>f acc (g x)) l a.
Proof. intros A B C f g l;induction l as [|h l IH];intros a;cbn;[reflexivity|apply IH]. Qed.
Lemma gt_seq_offset : forall n a,seq a n=map (fun k=>a+k) (seq 0 n).
Proof.
  induction n as [|n IH];intros a;[reflexivity|].
  cbn [seq map];rewrite Nat.add_0_r,IH,<-seq_shift,map_map;f_equal.
  apply map_ext;intros;lia.
Qed.

Section Value.
Variable s:gt_shape.
Variable t:gt_tile.
Variables A B:nat->Z.
Variable kact tile rho gam:nat.
Hypothesis Bk:0<gt_bk t.
(** The B window of the tile is the one of output row [r] (always, unless batched: see [gt_row_base_batch]). *)
Hypothesis Shared:forall k c,gt_b_index s (gt_row_base s t tile+rho) k c=gt_b_index s (gt_row_base s t tile) k c.
Let r:=gt_row_base s t tile+rho.
Let c:=gt_col_base s t tile+gam.
Let f:=fun acc k=>gt_step s (A (gt_a_index s r k)) (B (gt_b_index s r k c)) acc.

(** One window applies the source steps of its live positions. *)
Lemma gt_window_steps : forall kt acc,
  gt_window s t A B kact tile rho gam acc kt=fold_left f (seq (kt*gt_bk t) (gt_k_count t kact kt)) acc.
Proof.
  intros kt acc;unfold gt_window.
  rewrite (gt_seq_offset _ (kt*gt_bk t)),gt_fold_map;apply gt_fold_ext;intros a k Member.
  apply in_seq in Member;unfold gt_k_count in Member.
  unfold gt_stage_a,gt_stage_b;destruct (Nat.ltb_spec (kt*gt_bk t+k) kact) as [Live|Dead];[|lia].
  unfold f,r,c;rewrite Shared;reflexivity.
Qed.

(** The first [m] windows apply the steps of positions [0 .. min kact (m*BK) - 1]. *)
Lemma gt_windows_prefix : forall m,
  fold_left (gt_window s t A B kact tile rho gam) (seq 0 m) 0%Z=fold_left f (seq 0 (Nat.min kact (m*gt_bk t))) 0%Z.
Proof.
  induction m as [|m IH];[rewrite Nat.mul_0_l,Nat.min_0_r;reflexivity|].
  rewrite seq_S,fold_left_app,IH;cbn [fold_left];rewrite gt_window_steps.
  rewrite <-fold_left_app;f_equal.
  unfold gt_k_count;change (0+m) with m.
  destruct (Nat.le_gt_cases (m*gt_bk t) kact) as [Le|Gt].
  - replace (Nat.min kact (m*gt_bk t)) with (m*gt_bk t) by lia.
    replace (Nat.min kact (S m*gt_bk t)) with (m*gt_bk t+Nat.min (gt_bk t) (kact-m*gt_bk t)) by (cbn [Nat.mul];lia).
    rewrite seq_app;reflexivity.
  - replace (Nat.min kact (m*gt_bk t)) with kact by lia.
    replace (Nat.min kact (S m*gt_bk t)) with kact by (cbn [Nat.mul];lia).
    replace (Nat.min (gt_bk t) (kact-m*gt_bk t)) with 0 by lia.
    cbn [seq];rewrite app_nil_r;reflexivity.
Qed.

Theorem gt_tile_value_chain : gt_tile_value s t A B kact tile rho gam=gt_chain s A B kact r c.
Proof.
  unfold gt_tile_value;rewrite gt_windows_prefix.
  replace (Nat.min kact (gt_k_tiles t kact*gt_bk t)) with kact;[reflexivity|].
  unfold gt_k_tiles.
  pose proof (Nat.div_mod_eq (kact+gt_bk t-1) (gt_bk t)).
  pose proof (Nat.mod_upper_bound (kact+gt_bk t-1) (gt_bk t) ltac:(lia)).
  lia.
Qed.
End Value.
