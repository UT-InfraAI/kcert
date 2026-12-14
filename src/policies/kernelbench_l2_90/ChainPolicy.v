(** Error transport through #90's bias, LeakyReLU, learned sum, clamp and GELU. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lra.
From Flocq.Core Require Import Core.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding
  PolicyOperations PolicyTransport PolicyActivations.
From Kcert.Spec.machine Require Import Tf32ConvContraction Tf32MmaContraction.
From Kcert.Analyses.tf32conv Require Import Tf32ConvDischarge.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOutput.
From Kcert.Analyses.numerics Require Import Tf32ConvExact Tf32ConvNumerics Tf32MmaNumerics.
From Kcert.Policies.kernelbench_l2_54 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_tconv Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_activation_gemm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_gelu_gemm Require Import ChainPolicy.

Open Scope R_scope.

Definition l290_biased c b := policy_add c b.
Definition l290_leaky c b slope := policy_leaky_word slope (l290_biased c b).
Definition l290_added c b slope a := policy_add (l290_leaky c b slope) a.
Definition l290_clamped c b slope a := l2a_clamp (l290_added c b slope a).
Definition l290_word c b slope a := l2_gelu_word (l290_clamped c b slope a).

Definition l290_exact X b a :=
  policy_gelu_erf (policy_clamp (-1) 1 (policy_leaky (1/5) (X+fp32_word_real b)+fp32_word_real a)).

Definition l290_room c b slope a :=
  policy_finite b /\ policy_finite slope /\ policy_finite a /\ 0<=fp32_word_real slope /\
  Rabs (fp32_word_real c+fp32_word_real b)<=policy_overflow /\
  Rabs (fp32_word_real (l290_biased c b)*fp32_word_real slope)<=policy_overflow /\
  Rabs (fp32_word_real (l290_leaky c b slope)+fp32_word_real a)<=policy_overflow /\
  Rabs (fp32_word_real (l290_clamped c b slope a))<=bpow radix2 60.

Definition l290_leaky_error c b slope X E :=
  Rmax 1 (fp32_word_real slope)*(E+fp32_u*Rabs (fp32_word_real c+fp32_word_real b))+
  fp32_u*Rabs (policy_leaky (fp32_word_real slope) (fp32_word_real (l290_biased c b)))+policy_tiny+
  Rabs (fp32_word_real slope-1/5)*Rabs (X+fp32_word_real b).

Definition l290_bound c b slope a X E :=
  13/10*(l290_leaky_error c b slope X E+
    fp32_u*Rabs (fp32_word_real (l290_leaky c b slope)+fp32_word_real a))+
  l2_gelu_own (fp32_word_real (l290_clamped c b slope a)).

Lemma l290_tail : forall c b slope a X E,
  policy_finite c -> l290_room c b slope a -> Rabs (fp32_word_real c-X)<=E ->
  policy_finite (l290_word c b slope a) /\
  Rabs (fp32_word_real (l290_word c b slope a)-l290_exact X b a)<=l290_bound c b slope a X E.
Proof.
  intros c b slope a X E CF [BF [SF [AF [S0 [B [L [A G]]]]]]] Close.
  destruct (policy_transport_add_word _ _ _ _ CF BF B Close) as [BF' BC].
  destruct (policy_transport_leaky _ _ _ _ SF BF' S0 L BC) as [LF LC].
  set (base:=X+fp32_word_real b).
  set (word:=l290_leaky c b slope).
  assert (L' : Rabs (fp32_word_real word-policy_leaky (1/5) base)<=l290_leaky_error c b slope X E).
  { pose proof (l254_slope_delta (fp32_word_real slope) (1/5) base) as Literal.
    pose proof (policy_abs_sub_triangle (fp32_word_real word)
      (policy_leaky (fp32_word_real slope) base) (policy_leaky (1/5) base)) as Transport.
    unfold l290_leaky_error,word,base,l290_leaky,l290_biased in *;lra. }
  destruct (policy_transport_add_word _ _ _ _ LF AF A L') as [AF' AC].
  destruct (l2a_clamp_error _ _ _ AF' AC) as [KF KC].
  exact (l2_gelu_transport _ _ _ KF G KC).
Qed.

Theorem l290_original : forall s w x b oc p c bias slope a,
  (tg_terms s<=4096)%nat -> tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
  tc_output_related (tg_output_budget s w x b oc p) (tg_source_chain s w x b oc p) c ->
  l290_room c bias slope a ->
  policy_finite (l290_word c bias slope a) /\
  Rabs (fp32_word_real (l290_word c bias slope a)-l290_exact (tg_exact s w x b oc p) bias a)<=
  l290_bound c bias slope a (tg_exact s w x b oc p)
    (tg_exact_factor (tg_terms s)*tg_magnitude s w x b oc p+bpow radix2 (-60)).
Proof.
  intros s w x b oc p c bias slope a Terms WV XV WS XS Related Room.
  destruct (tg_published_exact _ _ _ _ _ _ _ Terms WV XV WS XS Related) as [CF C].
  exact (l290_tail _ _ _ _ _ _ CF Room C).
Qed.
