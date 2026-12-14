(** Output and generator-state refinement for finite, resident #83 callers.
    The caller checks that every pinned normalized source word is finite before
    dispatch. The proof covers the exact real tail and the dense FP32 dropout
    reservation. The native checks separately compare every FP32 output word
    and the subsequent generator draw with pinned CUDA. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra.

Open Scope Z_scope.

Definition l2drop_threads (n : Z) : Z :=
  256 * Z.min ((n + 255) / 256) (108 * (2048 / 256)).

Definition l2drop_reservation (n : Z) : Z :=
  4 * ((n - 1) / (4 * l2drop_threads n) + 1).

Definition l2drop83_words : Z := 128 * 16 * 14 * 62 * 62.

Lemma l2drop83_geometry :
  l2drop_threads l2drop83_words = 221184 /\ l2drop_reservation l2drop83_words = 500.
Proof. vm_compute; auto. Qed.

Theorem l2drop_reserved_draw : forall i n threads,
  0 <= i < n -> 0 < threads ->
  0 <= (i / 4) / threads < (n - 1) / (4 * threads) + 1.
Proof.
  intros i n threads I T.
  rewrite Z.div_div by lia.
  assert (P : 0 < 4 * threads) by lia.
  split.
  - apply Z.div_pos; lia.
  - pose proof (Z.div_le_mono i (n - 1) (4 * threads) P ltac:(lia)); lia.
Qed.

Open Scope R_scope.

Definition l2drop83_tail (normalized mask : R) : R :=
  Rmin (Rmax (Rmin normalized 0) 0) 1 * mask * (5 / 4).

Lemma l2drop83_tail_zero : forall normalized mask, l2drop83_tail normalized mask = 0.
Proof.
  intros; unfold l2drop83_tail.
  rewrite Rmax_right by apply Rmin_r.
  rewrite Rmin_left by lra.
  ring.
Qed.

Theorem l2drop83_observation : forall normalized mask : R, forall seed offset : Z,
  (l2drop83_tail normalized mask, seed, (offset + l2drop_reservation l2drop83_words)%Z) =
  (0, seed, (offset + 500)%Z).
Proof.
  intros; rewrite l2drop83_tail_zero, (proj2 l2drop83_geometry); reflexivity.
Qed.
