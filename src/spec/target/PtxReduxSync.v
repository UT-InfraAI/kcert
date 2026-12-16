(** * PTX [redux.sync.{add,min,max}.{s32,u32}] specification (PTX ISA 7.0+, sm_80 & sm_90a)

    Models warp-wide integer reduction [redux.sync.{add,min,max}.{s32,u32} d, a, 0xffffffff]
    over a full 32-lane warp:

    - Canonical 32-bit unsigned ([u32_wrap]) and two's-complement signed ([s32_of_u32])
      interpretations and the 5 integer operations ([ReduxAdd], [ReduxMinS32],
      [ReduxMaxS32], [ReduxMinU32], [ReduxMaxU32]);
    - Proofs of associativity ([redux_op_assoc]) and commutativity ([redux_op_comm]);
    - Proof that [redux_warp_eval] equals the evaluation of ANY hardware reduction
      binary tree over ANY permutation of the 32 warp lanes ([redux_tree_order_independent],
      [redux_balanced_tree_eq_warp]);
    - Conditional device premises [redux_sync_conformance], [a100_redux_sync_conformance],
      and [h100_redux_sync_conformance] (zero axioms). *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Sorting.Permutation Lia.
Import ListNotations.

Open Scope Z_scope.

(** ** 32-bit unsigned and two's-complement signed encodings *)

Definition u32_modulus : Z := 4294967296.
Definition s32_half : Z := 2147483648.

Definition u32_wrap (x : Z) : Z := x mod u32_modulus.

Definition s32_of_u32 (x : Z) : Z :=
  let u := u32_wrap x in
  if u <? s32_half then u else u - u32_modulus.

Lemma u32_wrap_range : forall x, 0 <= u32_wrap x < u32_modulus.
Proof.
  intros x. unfold u32_wrap, u32_modulus. apply Z.mod_pos_bound. lia.
Qed.

Lemma u32_wrap_idemp : forall x, u32_wrap (u32_wrap x) = u32_wrap x.
Proof.
  intros x. unfold u32_wrap, u32_modulus. apply Z.mod_mod. lia.
Qed.

Lemma u32_wrap_small : forall x, 0 <= x < u32_modulus -> u32_wrap x = x.
Proof.
  intros x Hx. unfold u32_wrap. apply Z.mod_small; exact Hx.
Qed.

Lemma s32_of_u32_range : forall x, -s32_half <= s32_of_u32 x < s32_half.
Proof.
  intros x. unfold s32_of_u32. pose proof (u32_wrap_range x).
  unfold u32_modulus, s32_half in *.
  destruct (Z.ltb_spec (u32_wrap x) 2147483648); lia.
Qed.

Lemma s32_of_u32_wrap : forall x, s32_of_u32 (u32_wrap x) = s32_of_u32 x.
Proof.
  intros x. unfold s32_of_u32. rewrite u32_wrap_idemp. reflexivity.
Qed.

Lemma s32_of_u32_of_s32 : forall s,
  -s32_half <= s < s32_half -> s32_of_u32 (u32_wrap s) = s.
Proof.
  intros s Hs. unfold s32_of_u32, u32_wrap, u32_modulus, s32_half in *.
  rewrite Z.mod_mod by lia.
  destruct (Z_lt_ge_dec s 0) as [Hneg|Hnonneg].
  - assert (Emod : s mod 4294967296 = s + 4294967296).
    { replace s with ((s + 4294967296) + (-1) * 4294967296) at 1 by lia.
      rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
    rewrite Emod. destruct (Z.ltb_spec (s + 4294967296) 2147483648); lia.
  - rewrite Z.mod_small by lia.
    destruct (Z.ltb_spec s 2147483648); lia.
Qed.

(** ** [redux.sync] operations *)

Inductive redux_op : Type :=
| ReduxAdd
| ReduxMinS32
| ReduxMaxS32
| ReduxMinU32
| ReduxMaxU32.

Definition redux_binop (op : redux_op) (a b : Z) : Z :=
  match op with
  | ReduxAdd    => u32_wrap (a + b)
  | ReduxMinS32 => u32_wrap (Z.min (s32_of_u32 a) (s32_of_u32 b))
  | ReduxMaxS32 => u32_wrap (Z.max (s32_of_u32 a) (s32_of_u32 b))
  | ReduxMinU32 => Z.min (u32_wrap a) (u32_wrap b)
  | ReduxMaxU32 => Z.max (u32_wrap a) (u32_wrap b)
  end.

Lemma redux_binop_range : forall op a b, 0 <= redux_binop op a b < u32_modulus.
Proof.
  intros [] a b; unfold redux_binop; try apply u32_wrap_range;
    pose proof (u32_wrap_range a); pose proof (u32_wrap_range b); lia.
Qed.

Lemma redux_binop_wrap_l : forall op a b,
  redux_binop op (u32_wrap a) b = redux_binop op a b.
Proof.
  intros [] a b; unfold redux_binop.
  - unfold u32_wrap, u32_modulus. rewrite Z.add_mod_idemp_l by lia. reflexivity.
  - rewrite s32_of_u32_wrap. reflexivity.
  - rewrite s32_of_u32_wrap. reflexivity.
  - rewrite u32_wrap_idemp. reflexivity.
  - rewrite u32_wrap_idemp. reflexivity.
Qed.

Lemma redux_binop_wrap_r : forall op a b,
  redux_binop op a (u32_wrap b) = redux_binop op a b.
Proof.
  intros [] a b; unfold redux_binop.
  - unfold u32_wrap, u32_modulus. rewrite Z.add_mod_idemp_r by lia. reflexivity.
  - rewrite s32_of_u32_wrap. reflexivity.
  - rewrite s32_of_u32_wrap. reflexivity.
  - rewrite u32_wrap_idemp. reflexivity.
  - rewrite u32_wrap_idemp. reflexivity.
Qed.

Theorem redux_op_comm : forall op a b,
  redux_binop op a b = redux_binop op b a.
Proof.
  intros [] a b; unfold redux_binop;
    try rewrite Z.add_comm;
    try rewrite Z.min_comm;
    try rewrite Z.max_comm;
    reflexivity.
Qed.

Theorem redux_op_assoc : forall op a b c,
  redux_binop op (redux_binop op a b) c = redux_binop op a (redux_binop op b c).
Proof.
  intros [] a b c; unfold redux_binop.
  - unfold u32_wrap, u32_modulus.
    rewrite Z.add_mod_idemp_l, Z.add_mod_idemp_r, Z.add_assoc by lia. reflexivity.
  - pose proof (s32_of_u32_range a); pose proof (s32_of_u32_range b); pose proof (s32_of_u32_range c).
    rewrite (s32_of_u32_of_s32 (Z.min (s32_of_u32 a) (s32_of_u32 b))) by lia.
    rewrite (s32_of_u32_of_s32 (Z.min (s32_of_u32 b) (s32_of_u32 c))) by lia.
    f_equal. rewrite Z.min_assoc. reflexivity.
  - pose proof (s32_of_u32_range a); pose proof (s32_of_u32_range b); pose proof (s32_of_u32_range c).
    rewrite (s32_of_u32_of_s32 (Z.max (s32_of_u32 a) (s32_of_u32 b))) by lia.
    rewrite (s32_of_u32_of_s32 (Z.max (s32_of_u32 b) (s32_of_u32 c))) by lia.
    f_equal. rewrite Z.max_assoc. reflexivity.
  - pose proof (u32_wrap_range a); pose proof (u32_wrap_range b); pose proof (u32_wrap_range c).
    rewrite (u32_wrap_small (Z.min (u32_wrap a) (u32_wrap b))) by lia.
    rewrite (u32_wrap_small (Z.min (u32_wrap b) (u32_wrap c))) by lia.
    rewrite Z.min_assoc. reflexivity.
  - pose proof (u32_wrap_range a); pose proof (u32_wrap_range b); pose proof (u32_wrap_range c).
    rewrite (u32_wrap_small (Z.max (u32_wrap a) (u32_wrap b))) by lia.
    rewrite (u32_wrap_small (Z.max (u32_wrap b) (u32_wrap c))) by lia.
    rewrite Z.max_assoc. reflexivity.
Qed.

(** ** Sequential warp fold and reduction-tree order independence *)

Definition redux_fold_lanes (op : redux_op) (words : nat -> Z) (lanes : list nat) : Z :=
  match lanes with
  | [] => 0
  | l0 :: rest =>
      fold_left (fun acc l => redux_binop op acc (words l)) rest (u32_wrap (words l0))
  end.

Definition redux_warp_eval (op : redux_op) (words : nat -> Z) : Z :=
  redux_fold_lanes op words (seq 0 32).

Lemma fold_left_redux_shift : forall op (words : nat -> Z) xs a b,
  fold_left (fun acc l => redux_binop op acc (words l)) xs (redux_binop op a b) =
  redux_binop op a (fold_left (fun acc l => redux_binop op acc (words l)) xs b).
Proof.
  intros op words xs. induction xs as [|x xs IH]; intros a b; [reflexivity|].
  cbn [fold_left]. rewrite redux_op_assoc. apply IH.
Qed.

Lemma redux_fold_lanes_app : forall op words l1 l2,
  l1 <> [] -> l2 <> [] ->
  redux_fold_lanes op words (l1 ++ l2) =
  redux_binop op (redux_fold_lanes op words l1) (redux_fold_lanes op words l2).
Proof.
  intros op words [|a l1] [|b l2] H1 H2; try contradiction.
  unfold redux_fold_lanes. cbn [app fold_left].
  rewrite fold_left_app. cbn [fold_left].
  rewrite <- redux_binop_wrap_r.
  apply fold_left_redux_shift.
Qed.

Lemma fold_left_redux_perm : forall op (words : nat -> Z) l1 l2 init,
  Permutation l1 l2 ->
  fold_left (fun acc l => redux_binop op acc (words l)) l1 init =
  fold_left (fun acc l => redux_binop op acc (words l)) l2 init.
Proof.
  intros op words l1 l2 init Hperm. revert init.
  induction Hperm as [| x l1 l2 _ IH | x y l | l1 l2 l3 _ IH1 _ IH2]; intros init.
  - reflexivity.
  - cbn [fold_left]. apply IH.
  - cbn [fold_left]. f_equal.
    rewrite !redux_op_assoc, (redux_op_comm op (words y) (words x)). reflexivity.
  - rewrite IH1. apply IH2.
Qed.

Theorem redux_fold_lanes_perm : forall op words l1 l2,
  Permutation l1 l2 ->
  redux_fold_lanes op words l1 = redux_fold_lanes op words l2.
Proof.
  intros op words l1 l2 Hperm.
  induction Hperm as [| x l1 l2 Hp IH | x y l | l1 l2 l3 _ IH1 _ IH2].
  - reflexivity.
  - unfold redux_fold_lanes. apply fold_left_redux_perm; exact Hp.
  - unfold redux_fold_lanes; cbn [fold_left].
    f_equal. rewrite redux_binop_wrap_l, redux_op_comm, <- redux_binop_wrap_l. reflexivity.
  - congruence.
Qed.

(** Arbitrary binary hardware reduction trees. *)
Inductive redux_tree : Type :=
| RtLeaf (lane : nat)
| RtNode (left right : redux_tree).

Fixpoint redux_tree_leaves (t : redux_tree) : list nat :=
  match t with
  | RtLeaf l => [l]
  | RtNode l r => redux_tree_leaves l ++ redux_tree_leaves r
  end.

Fixpoint redux_tree_eval (op : redux_op) (words : nat -> Z) (t : redux_tree) : Z :=
  match t with
  | RtLeaf l => u32_wrap (words l)
  | RtNode l r => redux_binop op (redux_tree_eval op words l) (redux_tree_eval op words r)
  end.

Lemma redux_tree_leaves_nonempty : forall t, redux_tree_leaves t <> [].
Proof.
  induction t as [l|l IHl r IHr]; cbn; [discriminate|].
  destruct (redux_tree_leaves l); [contradiction|discriminate].
Qed.

Theorem redux_tree_eval_eq_fold : forall op words t,
  redux_tree_eval op words t = redux_fold_lanes op words (redux_tree_leaves t).
Proof.
  intros op words. induction t as [l|l IHl r IHr]; [reflexivity|].
  cbn [redux_tree_eval redux_tree_leaves].
  rewrite IHl, IHr.
  symmetry. apply redux_fold_lanes_app; apply redux_tree_leaves_nonempty.
Qed.

(** Main order-independence theorem: ANY binary reduction tree whose leaves are a
    permutation of the 32 warp lanes evaluates identically to the sequential left-fold
    [redux_warp_eval]. *)
Theorem redux_tree_order_independent : forall op words t,
  Permutation (redux_tree_leaves t) (seq 0 32) ->
  redux_tree_eval op words t = redux_warp_eval op words.
Proof.
  intros op words t Hperm.
  rewrite redux_tree_eval_eq_fold.
  unfold redux_warp_eval.
  apply redux_fold_lanes_perm; exact Hperm.
Qed.

(** Concrete balanced 5-level binary reduction tree over lanes [0..31]. *)
Fixpoint redux_balanced_tree (depth start : nat) : redux_tree :=
  match depth with
  | 0%nat => RtLeaf start
  | S d => RtNode (redux_balanced_tree d start) (redux_balanced_tree d (start + Nat.pow 2 d))
  end.

Lemma redux_balanced_tree_leaves : forall d start,
  redux_tree_leaves (redux_balanced_tree d start) = seq start (Nat.pow 2 d).
Proof.
  induction d as [|d IH]; intros start; [reflexivity|].
  cbn [redux_balanced_tree redux_tree_leaves].
  replace (Nat.pow 2 (S d)) with (Nat.pow 2 d + Nat.pow 2 d)%nat by (cbn [Nat.pow]; lia).
  rewrite seq_app, IH, IH. reflexivity.
Qed.

Corollary redux_balanced_tree_eq_warp : forall op words,
  redux_tree_eval op words (redux_balanced_tree 5 0) = redux_warp_eval op words.
Proof.
  intros op words. apply redux_tree_order_independent.
  rewrite redux_balanced_tree_leaves. apply Permutation_refl.
Qed.

(** Exactness lemmas for [ReduxAdd], [ReduxMinS32], [ReduxMaxS32], [ReduxMinU32], [ReduxMaxU32]. *)

Lemma redux_fold_add_mod : forall l0 xs (words : nat -> Z),
  redux_fold_lanes ReduxAdd words (l0 :: xs) =
  (fold_left (fun acc l => acc + words l) (l0 :: xs) 0) mod u32_modulus.
Proof.
  intros l0 xs words.
  assert (Hgen : forall ys init,
    fold_left (fun acc l => redux_binop ReduxAdd acc (words l)) ys (u32_wrap init) =
    (fold_left (fun acc l => acc + words l) ys init) mod u32_modulus).
  { induction ys as [|y ys IH]; intros init; [reflexivity|].
    cbn [fold_left].
    replace (redux_binop ReduxAdd (u32_wrap init) (words y))
      with (u32_wrap (init + words y)).
    - apply IH.
    - unfold redux_binop, u32_wrap, u32_modulus. rewrite Z.add_mod_idemp_l by lia. reflexivity. }
  unfold redux_fold_lanes. cbn [fold_left]. rewrite Z.add_0_l. apply Hgen.
Qed.

Lemma redux_warp_add_mod : forall (words : nat -> Z),
  redux_warp_eval ReduxAdd words =
  (fold_left (fun acc l => acc + words l) (seq 0 32) 0) mod u32_modulus.
Proof.
  intros words. unfold redux_warp_eval.
  exact (redux_fold_add_mod 0%nat (seq 1 31) words).
Qed.

(** ** Conditional device premises (zero axioms) *)

Record redux_call : Type := mk_redux_call {
  rdx_present : nat -> bool;
  rdx_mask : Z;
  rdx_op : redux_op;
  rdx_words : nat -> Z
}.

(** Result returned to a lane; [None] when the call hangs or is undefined. *)
Definition redux_device : Type := redux_call -> nat -> option Z.

Definition redux_full_call (op : redux_op) (words : nat -> Z) : redux_call :=
  mk_redux_call (fun lane => Nat.ltb lane 32) 4294967295 op words.

Definition redux_sync_conformance (device : redux_device) : Prop :=
  forall op words lane,
    (lane < 32)%nat ->
    device (redux_full_call op words) lane = Some (redux_warp_eval op words).

(** The a100@v0 (sm_80) conditional device premise for [redux.sync.{add,min,max}.{s32,u32}]. *)
Definition a100_redux_sync_conformance (device : redux_device) : Prop :=
  redux_sync_conformance device.

(** The h100@v0 (sm_90a) conditional device premise for [redux.sync.{add,min,max}.{s32,u32}]. *)
Definition h100_redux_sync_conformance (device : redux_device) : Prop :=
  redux_sync_conformance device.

Theorem redux_sync_uniform : forall device,
  redux_sync_conformance device ->
  forall op words l1 l2,
    (l1 < 32)%nat -> (l2 < 32)%nat ->
    device (redux_full_call op words) l1 = device (redux_full_call op words) l2.
Proof.
  intros device Hconf op words l1 l2 Hl1 Hl2.
  rewrite (Hconf op words l1 Hl1), (Hconf op words l2 Hl2). reflexivity.
Qed.

Theorem redux_sync_matches_any_tree : forall device,
  redux_sync_conformance device ->
  forall op words t lane,
    Permutation (redux_tree_leaves t) (seq 0 32) ->
    (lane < 32)%nat ->
    device (redux_full_call op words) lane = Some (redux_tree_eval op words t).
Proof.
  intros device Hconf op words t lane Hperm Hl.
  rewrite (Hconf op words lane Hl), (redux_tree_order_independent op words t Hperm).
  reflexivity.
Qed.
