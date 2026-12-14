(** The published TF32 convolution budget composed with the pinned activation Models. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding FloatingExpApproxBound
 PolicyOperations PolicyTransport PolicyActivations.
From Kcert.Spec.machine Require Import Tf32ConvContraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOutput.
From Kcert.Analyses.tf32conv Require Import Tf32ConvDischarge.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics Tf32ConvNumerics Tf32ConvExact.
From Kcert.Policies.kernelbench_l2_conv_epilogue Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_tconv Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_65 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_82 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_gelu_gemm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_lse_gemm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_activation_gemm Require Import ChainPolicy.
Open Scope R_scope.

Definition l2v_conv_bound s w x b oc p :=
 tg_exact_factor (tg_terms s)*tg_magnitude s w x b oc p+bpow radix2 (-60).

Definition l2v_slope : Z := 1008981770.
Lemma l2v_slope_value : policy_finite l2v_slope /\ fp32_word_real l2v_slope=5368709/536870912.
Proof.
 split;[split;[unfold floating_raw_valid,l2v_slope;cbn;lia|apply expa_constant_finite;unfold l2v_slope;lia]|].
 unfold l2v_slope;replace (5368709/536870912) with (10737418/1073741824) by field.
 fp32_constant_value 10737418 1073741824.
Qed.

Lemma l2v_leaky_nonnegative : forall s x,0<=x -> policy_leaky s x=x.
Proof. intros s x H;unfold policy_leaky;destruct (Rle_dec 0 x);lra. Qed.

Definition l2v7_relu c bias := l2_relu_word (policy_add c bias).
Definition l2v7_leaky c bias := l2t_leaky l2v_slope (l2v7_relu c bias).
Definition l2v7_gelu c bias := l2_gelu_word (l2v7_leaky c bias).
Definition l2v7_sigmoid c bias := l2_sigmoid_word (l2v7_gelu c bias).
Definition l2v7_word c bias extra := policy_add (l2v7_sigmoid c bias) extra.
Definition l2v7_real X bias extra :=
 policy_sigmoid (policy_gelu_erf (Rmax (X+fp32_word_real bias) 0))+fp32_word_real extra.
Definition l2v7_bound c bias extra E :=
 let l:=l2v7_leaky c bias in
 let e:=l2a_biased_bound c bias E+fp32_u*Rabs (fp32_word_real (l2v7_relu c bias))+policy_tiny in
 (13/10*e+l2_gelu_own (fp32_word_real l))/4+l2_sigmoid_own+
 fp32_u*Rabs (fp32_word_real (l2v7_sigmoid c bias)+fp32_word_real extra).
Definition l2v7_room c bias extra :=
 policy_finite bias /\ policy_finite extra /\
 Rabs (fp32_word_real c+fp32_word_real bias)<=policy_overflow /\
 Rabs (fp32_word_real (l2v7_relu c bias))<=policy_overflow /\
 Rabs (fp32_word_real (l2v7_leaky c bias))<=bpow radix2 60 /\
 Rabs (fp32_word_real (l2v7_gelu c bias))<=policy_overflow /\
 Rabs (fp32_word_real (l2v7_sigmoid c bias)+fp32_word_real extra)<=policy_overflow.

Lemma l2v7_tail : forall c bias extra X E,
 policy_finite c -> l2v7_room c bias extra -> Rabs (fp32_word_real c-X)<=E ->
 policy_finite (l2v7_word c bias extra) /\
 Rabs (fp32_word_real (l2v7_word c bias extra)-l2v7_real X bias extra)<=l2v7_bound c bias extra E.
Proof.
 intros c bias extra X E CF [BF [XF [B [L [G [S A]]]]]] Close.
 destruct l2v_slope_value as [SF SV].
 destruct (policy_transport_add_word _ _ _ _ CF BF B Close) as [VF VE].
 destruct (l2_relu_word_real _ VF) as [RF RV].
 pose proof (policy_transport_relu _ _ _ VE) as RE.
 fold (l2v7_relu c bias) in RF,RV.
 assert (RN:0<=fp32_word_real (l2v7_relu c bias)) by (rewrite RV;apply Rmax_r).
 assert (RL:Rabs (fp32_word_real (l2v7_relu c bias)-Rmax (X+fp32_word_real bias) 0)<=
  l2a_biased_bound c bias E) by (rewrite RV;exact RE).
 assert (Product:Rabs (fp32_word_real (l2v7_relu c bias)*fp32_word_real l2v_slope)<=policy_overflow).
 { rewrite Rabs_mult,SV,(Rabs_pos_eq (5368709/536870912)) by lra.
   pose proof (Rabs_pos (fp32_word_real (l2v7_relu c bias)));lra. }
 destruct (l2t_leaky_transport l2v_slope (l2v7_relu c bias) _ _ SF
  ltac:(rewrite SV;lra) RF Product RL) as [LF LE].
 rewrite !l2v_leaky_nonnegative in LE by (try exact RN;apply Rmax_r).
 destruct (l2_gelu_transport _ _ _ LF G LE) as [GF GE].
 destruct (l2_sigmoid_transport _ _ _ GF S GE) as [OF OE].
 exact (policy_transport_add_word _ _ _ _ OF XF A OE).
Qed.

Theorem l2v7_original : forall s w x b oc p c bias extra,
 (tg_terms s<=4096)%nat -> tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
 tc_output_related (tg_output_budget s w x b oc p) (tg_source_chain s w x b oc p) c ->
 l2v7_room c bias extra ->
 policy_finite (l2v7_word c bias extra) /\
 Rabs (fp32_word_real (l2v7_word c bias extra)-l2v7_real (tg_exact s w x b oc p) bias extra)<=
 l2v7_bound c bias extra (l2v_conv_bound s w x b oc p).
Proof.
 intros s w x b oc p c bias extra K WV XV WS XS Rel Room.
 destruct (tg_published_exact _ _ _ _ _ _ _ K WV XV WS XS Rel) as [F E].
 exact (l2v7_tail _ _ _ _ _ F Room E).
Qed.

Definition l2v47_mish c bias := l2g_mish_word (policy_add c bias).
Definition l2v47_word c bias := l2_tanh_word (l2v47_mish c bias).
Definition l2v47_real X bias := tanh (policy_mish (X+fp32_word_real bias)).
Definition l2v47_bound c bias E :=
 8/5*l2a_biased_bound c bias E+l2a_mish_own (policy_add c bias)+
 l2_tanh_own (fp32_word_real (l2v47_mish c bias)).
Definition l2v47_room c bias :=
 policy_finite bias /\
 Rabs (fp32_word_real c+fp32_word_real bias)<=policy_overflow /\
 Rabs (fp32_word_real (policy_add c bias))<=80 /\
 Rabs (fp32_word_real (l2v47_mish c bias))<=bpow radix2 60.

Lemma l2v47_tail : forall c bias X E,
 policy_finite c -> l2v47_room c bias -> Rabs (fp32_word_real c-X)<=E ->
 policy_finite (l2v47_word c bias) /\
 Rabs (fp32_word_real (l2v47_word c bias)-l2v47_real X bias)<=l2v47_bound c bias E.
Proof.
 intros c bias X E CF [BF [B [M T]]] Close.
 destruct (policy_transport_add_word _ _ _ _ CF BF B Close) as [VF VE].
 destruct (l2a_mish_error _ _ _ VF M VE) as [MF ME].
 exact (l2a_tanh_error _ _ _ MF T ME).
Qed.

Theorem l2v47_original : forall s w x b oc p c bias,
 (tg_terms s<=4096)%nat -> tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
 tc_output_related (tg_output_budget s w x b oc p) (tg_source_chain s w x b oc p) c ->
 l2v47_room c bias ->
 policy_finite (l2v47_word c bias) /\
 Rabs (fp32_word_real (l2v47_word c bias)-l2v47_real (tg_exact s w x b oc p) bias)<=
 l2v47_bound c bias (l2v_conv_bound s w x b oc p).
Proof.
 intros s w x b oc p c bias K WV XV WS XS Rel Room.
 destruct (tg_published_exact _ _ _ _ _ _ _ K WV XV WS XS Rel) as [F E].
 exact (l2v47_tail _ _ _ _ F Room E).
Qed.
