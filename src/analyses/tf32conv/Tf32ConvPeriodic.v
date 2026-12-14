(** Unit-horizontal-dilation window offsets in the direct TF32 convolution.
    The producer indexes a 16-word contraction chunk into its staged rows.
    Only the offset table repeats. Absolute input rows retain their full extent. *)
From Stdlib Require Import Arith.PeanoNat Lia.

Definition tg_koff_period kw := Nat.lcm 16 kw.
Definition tg_period_chunks kw := tg_koff_period kw / 16.
Definition tg_window_koff kw rstride k :=
  (k / kw - (k / 16 * 16) / kw) * rstride + k mod kw.
Definition tg_periodic_index kw ch within := ch mod tg_period_chunks kw * 16 + within.

Lemma tg_koff_period_chunks : forall kw, 0 < kw ->
  0 < tg_period_chunks kw /\ tg_koff_period kw = tg_period_chunks kw * 16.
Proof.
  intros kw W. unfold tg_period_chunks, tg_koff_period.
  destruct (Nat.divide_lcm_l 16 kw) as [m M].
  assert (NZ : Nat.lcm 16 kw <> 0) by (intro H;apply Nat.lcm_eq_0 in H;lia).
  rewrite M, Nat.div_mul by lia. split;lia.
Qed.

Lemma tg_window_koff_shift : forall kw rstride k delta, 0 < kw ->
  Nat.divide 16 delta -> Nat.divide kw delta ->
  tg_window_koff kw rstride (k + delta) = tg_window_koff kw rstride k.
Proof.
  intros kw rs k d W [a A] [b B]. unfold tg_window_koff.
  assert (Base : (k+d)/16*16 = k/16*16+d).
  { rewrite A,Nat.div_add by lia. lia. }
  rewrite Base, B, !Nat.div_add, Nat.Div0.mod_add by lia.
  replace (k/kw+b-(k/16*16/kw+b)) with (k/kw-k/16*16/kw) by lia.
  reflexivity.
Qed.

Theorem tg_window_koff_periodic : forall kw rs k, 0 < kw ->
  tg_window_koff kw rs k = tg_window_koff kw rs (k mod tg_koff_period kw).
Proof.
  intros kw rs k W. set (p:=tg_koff_period kw).
  assert (D : k = k mod p + k/p*p) by (pose proof (Nat.div_mod_eq k p);nia).
  rewrite D at 1. apply tg_window_koff_shift;[exact W| |].
  - destruct (Nat.divide_lcm_l 16 kw) as [a A]. exists (k/p*a).
    unfold p,tg_koff_period at 2. rewrite A. nia.
  - destruct (Nat.divide_lcm_r 16 kw) as [a A]. exists (k/p*a).
    unfold p,tg_koff_period at 2. rewrite A. nia.
Qed.

(** Both fragment reads have within = 8*ks + lane mod 4 + 4*half.
    Reducing the chunk once gives exactly the flat periodic lookup. *)
Theorem tg_periodic_index_correct : forall kw ch within, 0 < kw -> within < 16 ->
  tg_periodic_index kw ch within = (ch*16+within) mod tg_koff_period kw /\
  tg_periodic_index kw ch within < tg_koff_period kw.
Proof.
  intros kw ch i W I. destruct (tg_koff_period_chunks kw W) as [Pos P].
  set (n:=tg_period_chunks kw) in *. unfold tg_periodic_index;fold n.
  pose proof (Nat.mod_upper_bound ch n ltac:(lia)) as R.
  pose proof (Nat.div_mod_eq ch n) as D.
  assert (Flat : ch*16+i = (ch mod n*16+i)+(ch/n)*tg_koff_period kw).
  { rewrite P. nia. }
  rewrite Flat, Nat.Div0.mod_add. rewrite (Nat.mod_small (ch mod n*16+i) (tg_koff_period kw)) by lia. split;lia.
Qed.

Theorem tg_fragment_koff_equal : forall kw rs ch ks lane half, 0 < kw -> ks < 2 -> half < 2 ->
  let i := 8*ks+lane mod 4+4*half in
  tg_periodic_index kw ch i < tg_koff_period kw /\
  tg_window_koff kw rs (tg_periodic_index kw ch i) = tg_window_koff kw rs (ch*16+i).
Proof.
  intros kw rs ch ks lane half W K H i.
  assert (I:i<16) by (unfold i;pose proof (Nat.mod_upper_bound lane 4 ltac:(lia));lia).
  destruct (tg_periodic_index_correct kw ch i W I) as [E B].
  split;[exact B|rewrite E;symmetry;apply tg_window_koff_periodic;exact W].
Qed.

(** Every representative is initialized by exactly one lane of the strided
    block-wide producer. *)
Theorem tg_koff_producer_owner : forall k words, k < words ->
  k mod 128 < 128 /\ k = k mod 128 + (k/128)*128 /\
  forall tid iter, tid < 128 -> k=tid+iter*128 -> tid=k mod 128 /\ iter=k/128.
Proof.
  intros k words B. pose proof (Nat.div_mod_eq k 128).
  pose proof (Nat.mod_upper_bound k 128 ltac:(lia)). repeat split;lia.
Qed.
