(** * The thread ranges of a role layout (KCert #1649 PR C; no premise)

    The staged epoch machine (spec/machine/EpochStep.v) lays its user roles out consecutively in role-id order:
    role [r] has [threads r] threads and starts at [layout_start threads r], the sum of the sizes of the roles
    before it ([role_start]). This file proves, without any premise, the facts of that layout that the PTX
    synchronisation premises of spec/target/Ptx*.v use: the ranges of distinct roles are disjoint, every thread
    below the layout total is in exactly one role's range, and a warp-aligned role's range is a union of whole
    warps (warp [w] is the threads [32 w .. 32 w + 31] of a one-dimensional block). *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
Import ListNotations.

(** ** The layout *)
Definition layout_sum (threads : role_id -> nat) (rs : list role_id) : nat :=
  fold_right (fun r acc => threads r + acc) 0 rs.
Definition layout_start (threads : role_id -> nat) (r : role_id) : nat := layout_sum threads (seq 0 r).
(** The threads of role [r], by [%tid.x]. *)
Definition role_thread_ids (threads : role_id -> nat) (r : role_id) : list nat :=
  seq (layout_start threads r) (threads r).
(** The threads of a list of roles. *)
Definition roles_thread_ids (threads : role_id -> nat) (rs : list role_id) : list nat :=
  flat_map (role_thread_ids threads) rs.
(** A list of threads is a union of whole warps. *)
Definition warp_closed (ts : list nat) : Prop :=
  forall t, In t ts -> forall l, l < 32 -> In (32 * (t / 32) + l) ts.

Lemma role_threads_sum_layout : forall st rs, role_threads_sum st rs = layout_sum (es_role_threads st) rs.
Proof. reflexivity. Qed.
Lemma role_start_layout : forall st r, role_start st r = layout_start (es_role_threads st) r.
Proof. reflexivity. Qed.

(** ** Facts of the layout *)
Lemma layout_sum_app : forall threads xs ys,
  layout_sum threads (xs ++ ys) = layout_sum threads xs + layout_sum threads ys.
Proof.
  intros threads xs ys; induction xs as [|x rest IH]; [reflexivity|].
  cbn [app layout_sum fold_right] in *. unfold layout_sum in IH |- *. cbn [fold_right]. rewrite IH. lia.
Qed.
Lemma layout_start_succ : forall threads r, layout_start threads (S r) = layout_start threads r + threads r.
Proof.
  intros threads r. unfold layout_start. rewrite seq_S, layout_sum_app. cbn. lia.
Qed.
Lemma layout_start_mono : forall threads r k, layout_start threads r <= layout_start threads (r + k).
Proof.
  intros threads r k; induction k as [|k IH]; [rewrite Nat.add_0_r; lia|].
  rewrite Nat.add_succ_r, layout_start_succ. lia.
Qed.
Lemma layout_start_after : forall threads r r', r < r' ->
  layout_start threads r + threads r <= layout_start threads r'.
Proof.
  intros threads r r' Hlt. replace r' with (S r + (r' - S r)) by lia.
  rewrite <- layout_start_succ. apply layout_start_mono.
Qed.

Lemma roles_thread_ids_length : forall threads rs, length (roles_thread_ids threads rs) = layout_sum threads rs.
Proof.
  intros threads rs; induction rs as [|r rest IH]; [reflexivity|].
  unfold roles_thread_ids in *. cbn [flat_map]. rewrite length_app, IH.
  unfold role_thread_ids. rewrite length_seq. reflexivity.
Qed.

(** The ranges of distinct roles are disjoint. *)
Lemma role_thread_ids_disjoint : forall threads r r' t, r <> r' ->
  In t (role_thread_ids threads r) -> ~ In t (role_thread_ids threads r').
Proof.
  intros threads r r' t Hne Hin Hin'. unfold role_thread_ids in *. apply in_seq in Hin, Hin'.
  destruct (Nat.lt_ge_cases r r') as [Hlt|Hge].
  - pose proof (layout_start_after threads r r' Hlt). lia.
  - assert (r' < r) by lia. pose proof (layout_start_after threads r' r ltac:(lia)). lia.
Qed.

Lemma NoDup_app_disjoint : forall (xs ys : list nat),
  NoDup xs -> NoDup ys -> (forall t, In t xs -> ~ In t ys) -> NoDup (xs ++ ys).
Proof.
  intros xs ys Hx; induction Hx as [|x rest Out Hrest IH]; intros Hy Hd; [exact Hy|].
  cbn [app]. constructor.
  - intros Hin. apply in_app_or in Hin as [Hin|Hin]; [contradiction|].
    exact (Hd x (or_introl eq_refl) Hin).
  - apply IH; [exact Hy|]. intros t Ht. apply Hd. right. exact Ht.
Qed.

(** The threads of a duplicate-free role list are duplicate-free. *)
Lemma roles_thread_ids_nodup : forall threads rs, NoDup rs -> NoDup (roles_thread_ids threads rs).
Proof.
  intros threads rs Hrs; induction Hrs as [|r rest Out Hrest IH]; [constructor|].
  unfold roles_thread_ids in *. cbn [flat_map]. apply NoDup_app_disjoint.
  - apply seq_NoDup.
  - exact IH.
  - intros t Ht Hin. apply in_flat_map in Hin as [r' [Hr' Hin]].
    assert (r <> r') by (intros ->; contradiction).
    exact (role_thread_ids_disjoint threads r r' t H Ht Hin).
Qed.

(** A warp-aligned range is a union of whole warps. *)
Lemma seq_warp_closed : forall a k, a mod 32 = 0 -> k mod 32 = 0 -> warp_closed (seq a k).
Proof.
  intros a k Ha Hk t Ht l Hl. apply in_seq in Ht. apply in_seq.
  pose proof (Nat.div_mod a 32 ltac:(lia)) as Da. pose proof (Nat.div_mod k 32 ltac:(lia)) as Dk.
  pose proof (Nat.div_mod t 32 ltac:(lia)) as Dt. pose proof (Nat.mod_upper_bound t 32 ltac:(lia)).
  rewrite Ha in Da. rewrite Hk in Dk. lia.
Qed.

Lemma warp_closed_flat_map : forall (f : nat -> list nat) xs,
  (forall x, In x xs -> warp_closed (f x)) -> warp_closed (flat_map f xs).
Proof.
  intros f xs Hf t Ht l Hl. apply in_flat_map in Ht as [x [Hx Ht]].
  apply in_flat_map. exists x. split; [exact Hx|]. exact (Hf x Hx t Ht l Hl).
Qed.

(** Every thread below the total of the first [n] roles is in exactly one of their ranges. *)
Lemma layout_role_of_thread : forall threads n t, t < layout_start threads n ->
  exists r, r < n /\ In t (role_thread_ids threads r) /\
    forall r', In t (role_thread_ids threads r') -> r' = r.
Proof.
  intros threads n t; induction n as [|n IH]; intros Ht; [unfold layout_start in Ht; cbn in Ht; lia|].
  assert (Exists : exists r, r < S n /\ In t (role_thread_ids threads r)).
  { destruct (Nat.lt_ge_cases t (layout_start threads n)) as [Hlt|Hge].
    - destruct (IH Hlt) as [r [Hr [Hin _]]]. exists r. split; [lia|exact Hin].
    - exists n. split; [lia|]. unfold role_thread_ids. apply in_seq.
      rewrite layout_start_succ in Ht. lia. }
  destruct Exists as [r [Hr Hin]]. exists r. split; [exact Hr|]. split; [exact Hin|].
  intros r' Hin'. destruct (Nat.eq_dec r' r) as [E|Ne]; [exact E|].
  exfalso. exact (role_thread_ids_disjoint threads r r' t (not_eq_sym Ne) Hin Hin').
Qed.
