(** * Shared Multi-GPU Collective Protocol Arithmetic & List/Peer-Dispatch Library
      (Layer 1 — Kcert.Analyses, Stdlib-only, 0 TCB)

    Factors shared pure Rocq [Stdlib] lemmas reused across Layer 1 collective
    protocol verification modules ([HostStreamBankReuse],
    [BoundedRingPipelineProtocol], [CollectiveKernelIR]):
    1. Modular ring/bank slot arithmetic ([lt_same_mod_add_le],
       [ring_slot_lt_WS], [ring_slot_inj]).
    2. Indexed [seq] / [map] / [concat] / [forallb] / [Forall] peer-dispatch
       lemmas ([seq_split_at], [nth_map_seq], [forallb_seq_intro],
       [forallb_seq_elim], [forallb_map_seq], [forall_concat_peer_skip],
       [in_concat_peer_skip_iff], [forallb_concat_peer_skip]).

    Minimal TCB: imports ONLY Rocq [Stdlib]. Zero custom axioms. Zero [Admitted]. *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
Import ListNotations.
Open Scope nat_scope.

(** ** 1. Modular Ring & Bank Indexing Arithmetic *)

Lemma lt_same_mod_add_le : forall B a b,
  1 <= B -> a < b -> a mod B = b mod B -> a + B <= b.
Proof.
  intros B a b HB Hlt Hmod.
  pose proof (Nat.div_mod a B ltac:(lia)) as Ha.
  pose proof (Nat.div_mod b B ltac:(lia)) as Hb.
  assert (Hq : a / B < b / B) by nia.
  nia.
Qed.

Lemma ring_slot_lt_WS : forall W S p t,
  1 <= S -> p < W -> p * S + (t mod S) < W * S.
Proof.
  intros W S p t HS Hp.
  pose proof (Nat.mod_upper_bound t S ltac:(lia)).
  nia.
Qed.

Lemma ring_slot_inj : forall S g1 s1 g2 s2,
  s1 < S -> s2 < S ->
  g1 * S + s1 = g2 * S + s2 ->
  g1 = g2 /\ s1 = s2.
Proof.
  intros S g1 s1 g2 s2 Hs1 Hs2 Heq.
  assert (Hg : g1 = g2) by nia.
  split; [exact Hg | nia].
Qed.

(** ** 2. Indexed [seq] & Peer-Dispatch List Helpers *)

Lemma seq_split_at : forall W x,
  x < W ->
  seq 0 W = seq 0 x ++ x :: seq (Datatypes.S x) (W - Datatypes.S x).
Proof.
  intros W x Hx.
  replace W with (x + Datatypes.S (W - Datatypes.S x)) at 1 by lia.
  rewrite seq_app. reflexivity.
Qed.

Lemma nth_map_seq : forall {A : Type} (f : nat -> A) W g d,
  g < W ->
  nth g (map f (seq 0 W)) d = f g.
Proof.
  intros A f W g d Hg.
  rewrite nth_indep with (d' := f 0) by (rewrite length_map, length_seq; exact Hg).
  rewrite map_nth, seq_nth by exact Hg.
  reflexivity.
Qed.

Lemma forallb_seq_intro : forall f start len,
  (forall x, start <= x < start + len -> f x = true) ->
  forallb f (seq start len) = true.
Proof.
  intros f start len Hf.
  apply forallb_forall. intros x Hin.
  apply in_seq in Hin. apply Hf; exact Hin.
Qed.

Lemma forallb_seq_elim : forall f start len x,
  forallb f (seq start len) = true ->
  start <= x < start + len ->
  f x = true.
Proof.
  intros f start len x Hall Hx.
  eapply forallb_forall in Hall; [exact Hall | apply in_seq; exact Hx].
Qed.

Lemma forallb_map_seq : forall {A : Type} (pred : A -> bool) (f : nat -> A) start len,
  (forall p, start <= p < start + len -> pred (f p) = true) ->
  forallb pred (map f (seq start len)) = true.
Proof.
  intros A pred f start len Hp.
  apply forallb_forall. intros x Hin.
  apply in_map_iff in Hin as [p [<- Hp_in]].
  apply in_seq in Hp_in. apply Hp; exact Hp_in.
Qed.

Lemma in_concat_peer_skip_iff : forall {A : Type} (f : nat -> A) g start len y,
  In y (concat (map (fun p => if p =? g then [] else [f p]) (seq start len))) <->
  exists p, start <= p < start + len /\ p <> g /\ y = f p.
Proof.
  intros A f g start len y. split.
  - intros Hin.
    apply in_concat in Hin as [l [Hl Hy]].
    apply in_map_iff in Hl as [p [<- Hp_in]].
    apply in_seq in Hp_in.
    destruct (Nat.eqb_spec p g) as [-> | Hne]; [contradiction |].
    cbn [In] in Hy. destruct Hy as [<- | []].
    exists p. exact (conj Hp_in (conj Hne eq_refl)).
  - intros [p [Hlo [Hne ->]]].
    apply in_concat. exists [f p]. split.
    + apply in_map_iff. exists p.
      rewrite (proj2 (Nat.eqb_neq _ _) Hne).
      split; [reflexivity | apply in_seq; exact Hlo].
    + left. reflexivity.
Qed.

Lemma forall_concat_peer_skip : forall {A : Type} (P : A -> Prop) (f : nat -> A) g start len,
  (forall p, start <= p < start + len -> p <> g -> P (f p)) ->
  Forall P (concat (map (fun p => if p =? g then [] else [f p]) (seq start len))).
Proof.
  intros A P f g start len Hp.
  apply Forall_forall. intros y Hin.
  apply in_concat_peer_skip_iff in Hin as [p [Hrng [Hne ->]]].
  apply Hp; assumption.
Qed.

Lemma forallb_concat_peer_skip : forall {A : Type} (pred : A -> bool) (f : nat -> A) g start len,
  (forall p, start <= p < start + len -> p <> g -> pred (f p) = true) ->
  forallb pred (concat (map (fun p => if p =? g then [] else [f p]) (seq start len))) = true.
Proof.
  intros A pred f g start len Hp.
  apply forallb_forall. intros y Hin.
  apply in_concat_peer_skip_iff in Hin as [p [Hrng [Hne ->]]].
  apply Hp; assumption.
Qed.
