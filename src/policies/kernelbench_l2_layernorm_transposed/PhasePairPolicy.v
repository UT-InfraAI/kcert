(** #34: width-phase pairs gather the exact real terms of the transposed model. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra.
From Flocq.Core Require Import Core.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding PolicyOperations
  PolicyTransport PolicySums.
From Kcert.Spec.machine Require Import Tf32ConvContraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOutput.
From Kcert.Analyses.tf32conv Require Import Tf32ConvDischarge.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics Tf32ConvNumerics Tf32ConvExact.
Open Scope R_scope.

Lemma l234_pair_axis : forall q parity i weight:Z,
  (0<=parity<2)%Z -> (0<=weight<4)%Z ->
  (2*i+weight-1=2*q+parity)%Z <->
  (0<=i-q-parity+1<2 /\ weight=3-(2*(i-q-parity+1)+parity))%Z.
Proof. intros;split;intros;lia. Qed.

Lemma l234_pair_window : forall length output:Z,
  (0<=output<2*length)%Z ->
  let parity := (output mod 2)%Z in
  let half := (output/2)%Z in
  (output=2*half+parity /\ 0<=parity<2 /\ 0<=half+parity<=length)%Z.
Proof.
  intros length output Range.
  pose proof (Z.div_mod output 2 ltac:(lia)).
  pose proof (Z.mod_pos_bound output 2 ltac:(lia)).
  lia.
Qed.

Definition l234_pair_tap parity tap := (3-(2*tap+parity))%nat.

Lemma l234_pair_axis_sum : forall parity (f:nat->R), (parity<2)%nat ->
  policy_sum 4 (fun tap=>if Nat.eqb (tap mod 2) parity then f (3-tap)%nat else 0) =
  policy_sum 2 (fun tap=>f (l234_pair_tap parity tap)).
Proof.
  intros parity f Range.
  assert (parity=0%nat \/ parity=1%nat) as [E|E] by lia;subst parity.
  - change (0+f 3%nat+0+f 1%nat+0=0+f 3%nat+f 1%nat);ring.
  - change (0+0+f 2%nat+0+f 0%nat=0+f 2%nat+f 0%nat);ring.
Qed.

Theorem l234_pair_terms : forall C pd ph pw (term:nat->nat->nat->nat->R),
  (pd<2)%nat -> (ph<2)%nat -> (pw<2)%nat ->
  policy_sum C (fun c=>policy_sum 4 (fun td=>if Nat.eqb (td mod 2) pd then
    policy_sum 4 (fun th=>if Nat.eqb (th mod 2) ph then
      policy_sum 4 (fun tw=>if Nat.eqb (tw mod 2) pw then
        term c (3-td)%nat (3-th)%nat (3-tw)%nat else 0)
      else 0)
    else 0)) =
  policy_sum 2 (fun h=>policy_sum 2 (fun w=>policy_sum 2 (fun d=>policy_sum C (fun c=>
    term c (l234_pair_tap pd d) (l234_pair_tap ph h) (l234_pair_tap pw w))))).
Proof.
  intros C pd ph pw term D H W.
  set (f:=fun c d h w=>term c (l234_pair_tap pd d) (l234_pair_tap ph h) (l234_pair_tap pw w)).
  transitivity (policy_sum C (fun c=>policy_sum 2 (fun d=>policy_sum 2 (fun h=>policy_sum 2 (f c d h))))).
  - apply policy_sum_ext;intros c _.
    rewrite (l234_pair_axis_sum pd (fun td=>policy_sum 4 (fun th=>
      if Nat.eqb (th mod 2) ph then policy_sum 4 (fun tw=>
        if Nat.eqb (tw mod 2) pw then term c td (3-th)%nat (3-tw)%nat else 0)
      else 0)) D).
    apply policy_sum_ext;intros d _.
    rewrite (l234_pair_axis_sum ph (fun th=>policy_sum 4 (fun tw=>
      if Nat.eqb (tw mod 2) pw then term c (l234_pair_tap pd d) th (3-tw)%nat else 0)) H).
    apply policy_sum_ext;intros h _.
    exact (l234_pair_axis_sum pw (term c (l234_pair_tap pd d) (l234_pair_tap ph h)) W).
  - rewrite policy_sum_swap.
    transitivity (policy_sum 2 (fun d=>policy_sum 2 (fun h=>policy_sum 2 (fun w=>
      policy_sum C (fun c=>f c d h w))))).
    + apply policy_sum_ext;intros d _;rewrite policy_sum_swap.
      apply policy_sum_ext;intros h _;apply policy_sum_swap.
    + rewrite policy_sum_swap;apply policy_sum_ext;intros h _;apply policy_sum_swap.
Qed.

Theorem l234_pair_conv_bias : forall s w x b oc p c bias X,
  (tg_terms s<=4096)%nat -> tc_words_valid w -> tc_words_valid x ->
  tc_words_small w -> tc_words_small x ->
  tc_output_related (tg_output_budget s w x b oc p) (tg_source_chain s w x b oc p) c ->
  tg_exact s w x b oc p=X ->
  policy_finite bias -> Rabs (fp32_word_real c+fp32_word_real bias)<=policy_overflow ->
  policy_finite (policy_add c bias) /\
  Rabs (fp32_word_real (policy_add c bias)-(X+fp32_word_real bias))<=
  tg_exact_factor (tg_terms s)*tg_magnitude s w x b oc p+bpow radix2 (-60)+
  fp32_u*Rabs (fp32_word_real c+fp32_word_real bias).
Proof.
  intros s w x b oc p c bias X Terms WV XV WS XS Related <- BF Room.
  destruct (tg_published_exact _ _ _ _ _ _ _ Terms WV XV WS XS Related) as [CF Bound].
  exact (policy_transport_add_word _ _ _ _ CF BF Room Bound).
Qed.
