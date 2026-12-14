(** #3: tap-exact phase pairs of the 3-tap stride-2 transposed convolution, read in place. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra.
From Kcert.Spec.numerics Require Import PolicySums.
Open Scope R_scope.

(** Output [2*q + r] of a 3-tap, stride-2, padding-1 axis reads input [q + k] at tap [1 + r - 2*k],
    exactly for [0 <= k <= r]. *)
Lemma l203_pair_axis : forall q parity i tap:Z,
  (0<=parity<2)%Z -> (0<=tap<3)%Z ->
  (2*i+tap-1=2*q+parity)%Z <->
  (0<=i-q<=parity /\ tap=1+parity-2*(i-q))%Z.
Proof. intros;split;intros;lia. Qed.

Definition l203_pair_tap parity local := (1+parity-2*local)%nat.

(** The weight-pack spelling [(r + 1 + 4*k) mod 3] is the tap for every local tap of the phase. *)
Lemma l203_pair_tap_spelling : forall parity local, (local<=parity<2)%nat ->
  ((parity+1+4*local) mod 3)%nat=l203_pair_tap parity local.
Proof.
  intros parity local Range;unfold l203_pair_tap.
  assert ((parity,local)=(0,0) \/ (parity,local)=(1,0) \/ (parity,local)=(1,1))%nat as [E|[E|E]] by
    (destruct parity as [|[|]];destruct local as [|[|]];auto;lia);
  injection E as -> ->;reflexivity.
Qed.

(** The taps of one axis whose parity matches the output phase. *)
Lemma l203_pair_axis_sum : forall parity (f:nat->R), (parity<2)%nat ->
  policy_sum 3 (fun tap=>if Nat.eqb ((tap+1) mod 2) parity then f tap else 0) =
  policy_sum (1+parity) (fun local=>f (l203_pair_tap parity local)).
Proof.
  intros parity f Range.
  assert (parity=0%nat \/ parity=1%nat) as [E|E] by lia;subst parity.
  - change (0+0+f 1%nat+0=0+f 1%nat);ring.
  - change (0+f 0%nat+0+f 2%nat=0+f 2%nat+f 0%nat);ring.
Qed.

(** A width pair runs two local taps; width phase 0 has a +0 weight at its second one. *)
Lemma l203_pair_width_sum : forall parity (f:nat->R), (parity<2)%nat ->
  policy_sum (1+parity) (fun local=>f (l203_pair_tap parity local)) =
  policy_sum 2 (fun local=>if Nat.leb local parity then f (l203_pair_tap parity local) else 0).
Proof.
  intros parity f Range.
  assert (parity=0%nat \/ parity=1%nat) as [E|E] by lia;subst parity.
  - change (0+f 1%nat=0+f 1%nat+0);ring.
  - reflexivity.
Qed.

(** The real terms of output phase (pd, ph, pw) are the terms of its paired row-run contraction, in the
    packed term order (height tap, width tap, depth plane, input channel). *)
Theorem l203_pair_terms : forall C pd ph pw (term:nat->nat->nat->nat->R),
  (pd<2)%nat -> (ph<2)%nat -> (pw<2)%nat ->
  policy_sum C (fun c=>policy_sum 3 (fun td=>if Nat.eqb ((td+1) mod 2) pd then
    policy_sum 3 (fun th=>if Nat.eqb ((th+1) mod 2) ph then
      policy_sum 3 (fun tw=>if Nat.eqb ((tw+1) mod 2) pw then term c td th tw else 0)
    else 0)
  else 0)) =
  policy_sum (1+ph) (fun h=>policy_sum 2 (fun w=>policy_sum (1+pd) (fun d=>policy_sum C (fun c=>
    if Nat.leb w pw then term c (l203_pair_tap pd d) (l203_pair_tap ph h) (l203_pair_tap pw w) else 0)))).
Proof.
  intros C pd ph pw term D H W.
  set (f:=fun c d h w=>if Nat.leb w pw then
    term c (l203_pair_tap pd d) (l203_pair_tap ph h) (l203_pair_tap pw w) else 0).
  transitivity (policy_sum C (fun c=>policy_sum (1+pd) (fun d=>policy_sum (1+ph) (fun h=>
    policy_sum 2 (f c d h))))).
  - apply policy_sum_ext;intros c _.
    rewrite (l203_pair_axis_sum pd (fun td=>policy_sum 3 (fun th=>
      if Nat.eqb ((th+1) mod 2) ph then policy_sum 3 (fun tw=>
        if Nat.eqb ((tw+1) mod 2) pw then term c td th tw else 0)
      else 0)) D).
    apply policy_sum_ext;intros d _.
    rewrite (l203_pair_axis_sum ph (fun th=>policy_sum 3 (fun tw=>
      if Nat.eqb ((tw+1) mod 2) pw then term c (l203_pair_tap pd d) th tw else 0)) H).
    apply policy_sum_ext;intros h _.
    rewrite (l203_pair_axis_sum pw (term c (l203_pair_tap pd d) (l203_pair_tap ph h)) W).
    exact (l203_pair_width_sum pw (term c (l203_pair_tap pd d) (l203_pair_tap ph h)) W).
  - rewrite policy_sum_swap.
    transitivity (policy_sum (1+pd) (fun d=>policy_sum (1+ph) (fun h=>policy_sum 2 (fun w=>
      policy_sum C (fun c=>f c d h w))))).
    + apply policy_sum_ext;intros d _;rewrite policy_sum_swap.
      apply policy_sum_ext;intros h _;apply policy_sum_swap.
    + rewrite policy_sum_swap;apply policy_sum_ext;intros h _;apply policy_sum_swap.
Qed.

(** In-place reads: logical coordinate [2*q + r] has phase [r] and quotient [q]. The statistics lane
    [W] reads phase [W mod 2] at word [W / 2]; the pool's window element [dx] of [x] is [2*x + dx]. *)
Lemma l203_pair_place : forall Q q parity:Z,
  (0<=parity<2)%Z -> (0<=q<Q)%Z ->
  ((2*q+parity) mod 2=parity /\ (2*q+parity)/2=q /\ 0<=2*q+parity<2*Q)%Z.
Proof.
  intros Q q parity P R.
  rewrite (Z.add_comm (2*q) parity),(Z.mul_comm 2 q),Z_mod_plus_full,Z_div_plus_full by lia.
  rewrite Z.mod_small,Z.div_small by lia;lia.
Qed.

Lemma l203_pair_lane : forall lanes lane:Z, (0<=lane<2*lanes)%Z ->
  (lane=2*(lane/2)+lane mod 2 /\ 0<=lane mod 2<2 /\ 0<=lane/2<lanes)%Z.
Proof.
  intros lanes lane Range.
  pose proof (Z.div_mod lane 2 ltac:(lia)).
  pose proof (Z.mod_pos_bound lane 2 ltac:(lia)).
  lia.
Qed.

(** Each mixed-radix digit of a packed address is determined by the address, so the in-place reads of
    distinct logical words are distinct packed words. *)
Lemma l203_pair_digit : forall B a b a' b':Z,
  (0<=b<B)%Z -> (0<=b'<B)%Z -> (a*B+b=a'*B+b')%Z -> a=a' /\ b=b'.
Proof.
  intros B a b a' b' R R' E.
  assert (a=a')%Z as <-.
  { destruct (Z.lt_trichotomy a a') as [L|[L|L]];[| exact L |].
    - assert (a*B+B<=a'*B)%Z by nia;lia.
    - assert (a'*B+B<=a*B)%Z by nia;lia. }
  split;lia.
Qed.
