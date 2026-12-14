(** Forward error bounds for the complete pinned L2 #48 and #60 Models.
    The original-shape checks bind the emitted stages to these word functions. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding FloatingExpApproxBound
  PolicyOperations PolicyTransport PolicySums PolicyChains PolicyNormalization PolicyMoments PolicyActivations.
From Kcert.Spec.machine Require Import Tf32ConvContraction Tf32MmaContraction.
From Kcert.Analyses.tf32conv Require Import Tf32ConvDischarge.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOutput.
From Kcert.Analyses.numerics Require Import Tf32ConvExact Tf32ConvNumerics Tf32MmaNumerics.
From Kcert.Policies.kernelbench_l2_65 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_82 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_activation_gemm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_norm_chain Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_lse_conv Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_conv_norm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_gemm_groupnorm Require Import ChainPolicy.
Open Scope R_scope.

(** The Model's ConvTranspose3d scatters input i, original tap t, to
    2*i+t-1. The source gathers with flipped tap 2-t. Apply on each axis,
    keeping the gather only when the recovered input coordinate is in range. *)
Lemma l2z_transposed_axis : forall o i t:Z,
 (0<=t<3)%Z ->
 ((o=2*i+t-1)%Z <->
  ((o+(2-t)-1) mod 2=0 /\ (o+(2-t)-1)/2=i)%Z).
Proof.
 intros o i t T;split.
 - intros ->;replace (2*i+t-1+(2-t)-1)%Z with (i*2)%Z by ring.
   rewrite Z.mod_mul,Z.div_mul by lia;auto.
 - intros [R D];pose proof (Z.div_mod (o+(2-t)-1) 2 ltac:(lia));lia.
Qed.

Lemma l2z_group_address : forall b groups channels depth height width g c d h w,
 (b*(groups*channels)*(depth*height*width)+(g*channels+c)*(depth*height*width)+
   (d*height+h)*width+w)%nat =
 (((b*groups+g)*(channels*depth)+(c*depth+d))*height*width+h*width+w)%nat.
Proof. intros;ring. Qed.

Definition l2z48_scaled c bias scale := policy_multiply (policy_add c bias) scale.
Definition l2z48_product c bias scale multiplier :=
 policy_multiply (l2_tanh_word (l2z48_scaled c bias scale)) multiplier.
Definition l2z48_word c bias scale multiplier := l2_sigmoid_word (l2z48_product c bias scale multiplier).
Definition l2z48_exact X bias scale multiplier :=
 policy_sigmoid (tanh ((X+fp32_word_real bias)*fp32_word_real scale)*fp32_word_real multiplier).
Definition l2z48_bound c bias scale multiplier E :=
 let a:=l2z48_scaled c bias scale in
 let e:=Rabs (fp32_word_real scale)*l2a_biased_bound c bias E+
    fp32_u*Rabs (fp32_word_real (policy_add c bias)*fp32_word_real scale)+policy_tiny in
 (Rabs (fp32_word_real multiplier)*(e+l2_tanh_own (fp32_word_real a))+
   fp32_u*Rabs (fp32_word_real (l2_tanh_word a)*fp32_word_real multiplier)+policy_tiny)/4+l2_sigmoid_own.
Definition l2z48_room c bias scale multiplier :=
 policy_finite bias /\ policy_finite scale /\ policy_finite multiplier /\
 Rabs (fp32_word_real c+fp32_word_real bias)<=policy_overflow /\
 Rabs (fp32_word_real (policy_add c bias)*fp32_word_real scale)<=policy_overflow /\
 Rabs (fp32_word_real (l2z48_scaled c bias scale))<=bpow radix2 60 /\
 Rabs (fp32_word_real (l2_tanh_word (l2z48_scaled c bias scale))*fp32_word_real multiplier)<=policy_overflow /\
 Rabs (fp32_word_real (l2z48_product c bias scale multiplier))<=policy_overflow.

Lemma l2z48_tail : forall c bias scale multiplier X E,
 policy_finite c -> l2z48_room c bias scale multiplier -> Rabs (fp32_word_real c-X)<=E ->
 policy_finite (l2z48_word c bias scale multiplier) /\
 Rabs (fp32_word_real (l2z48_word c bias scale multiplier)-l2z48_exact X bias scale multiplier)<=
 l2z48_bound c bias scale multiplier E.
Proof.
 intros c bias scale multiplier X E CF [BF [SF [MF [A [B [C [D F]]]]]]] Close.
 destruct (policy_transport_add_word _ _ _ _ CF BF A Close) as [AF AE].
 destruct (policy_transport_scale _ _ _ _ AF SF B AE) as [VF VE].
 destruct (l2a_tanh_error _ _ _ VF C VE) as [TF TE].
 destruct (policy_transport_scale _ _ _ _ TF MF D TE) as [PF PE].
 exact (l2_sigmoid_transport _ _ _ PF F PE).
Qed.

Theorem l2z48_original : forall s w x b oc p c bias scale multiplier,
 (tg_terms s<=4096)%nat -> tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
 tc_output_related (tg_output_budget s w x b oc p) (tg_source_chain s w x b oc p) c ->
 l2z48_room c bias scale multiplier ->
 policy_finite (l2z48_word c bias scale multiplier) /\
 Rabs (fp32_word_real (l2z48_word c bias scale multiplier)-l2z48_exact (tg_exact s w x b oc p) bias scale multiplier)<=
 l2z48_bound c bias scale multiplier (tg_exact_factor (tg_terms s)*tg_magnitude s w x b oc p+bpow radix2 (-60)).
Proof.
 intros s w x b oc p c bias scale multiplier K WV XV WS XS Related Room.
 destruct (tg_published_exact _ _ _ _ _ _ _ K WV XV WS XS Related) as [CF Close].
 exact (l2z48_tail _ _ _ _ _ _ CF Room Close).
Qed.

(** Strict FP32 gather fold of the present terms in the original weight
    layout, with a conservative upper bound on its term count. *)
Definition l2z_ordered_bound K M :=
 ((1+fp32_u)^K-1)*M+INR K*(1+fp32_u)^K*policy_tiny.
Lemma l2z60_ordered_lane : forall a b n K,
 (n<=K)%nat -> (forall k,(k<n)%nat -> policy_finite (a k) /\ policy_finite (b k)) ->
 (1+fp32_u)^n*policy_product_abs a b n+(INR n+1)*(1+fp32_u)^n*policy_tiny<=policy_overflow ->
 policy_finite (policy_fma_chain a b n) /\
 Rabs (fp32_word_real (policy_fma_chain a b n)-policy_product_sum a b n)<=
 l2z_ordered_bound K (policy_product_abs a b n).
Proof.
 intros a b n K NK Words Room.
 destruct (policy_fma_chain_error _ _ _ Words Room) as [F E];split;[exact F|].
 apply Rle_trans with (1:=E);unfold l2z_ordered_bound.
 pose proof policy_constants_positive as [U [Tiny _]].
 pose proof (policy_pow_monotone fp32_u n K ltac:(lra) NK) as Pow.
 assert (P0:0<=(1+fp32_u)^n) by (left;apply pow_lt;lra).
 assert (M:0<=policy_product_abs a b n) by (apply policy_sum_nonneg;intros;apply Rabs_pos).
 assert (I:INR n<=INR K) by (apply le_INR;exact NK).
 assert (I0:0<=INR n) by apply pos_INR.
 assert (L:INR n*(1+fp32_u)^n<=INR K*(1+fp32_u)^K) by (apply Rmult_le_compat;lra).
 assert (R:((1+fp32_u)^n-1)*policy_product_abs a b n<=
           ((1+fp32_u)^K-1)*policy_product_abs a b n) by (apply Rmult_le_compat_r;lra).
 nra.
Qed.

Definition l2z60_z c bias := l2a_swish (policy_add c bias).
Definition l2z60_swish X bias := l2gn_swish_exact (X+fp32_word_real bias).
Definition l2z60_swish_bound c bias E :=
 l2a_swish_bound (policy_add c bias) (l2a_biased_bound c bias E).
Lemma l2z60_prefix : forall c bias X E,
 l2gn_linear_room c bias X E -> l2gn_swish_room (policy_add c bias) ->
 policy_finite (l2z60_z c bias) /\
 Rabs (fp32_word_real (l2z60_z c bias)-l2z60_swish X bias)<=l2z60_swish_bound c bias E.
Proof.
 intros c bias X E [CF [BF [Add Close]]] [S P].
 destruct (policy_transport_add_word _ _ _ _ CF BF Add Close) as [AF AE].
 exact (l2a_swish_error _ _ _ AF S P AE).
Qed.

(** The pinned CUDA HardSwish ends with multiply by RN(1/6). *)
Definition l2z_sixth : Z := 1042983595.
Lemma l2z_sixth_value : policy_finite l2z_sixth /\ fp32_word_real l2z_sixth=11184811/67108864.
Proof.
 split;[split;[unfold floating_raw_valid,l2z_sixth;cbn;lia|apply expa_constant_finite;unfold l2z_sixth;lia]|].
 unfold l2z_sixth;fp32_constant_value 11184811 67108864.
Qed.

Definition l2z_hard_gate t := l2n_clamp_word 0%Z l2l_six (policy_add t l2l_three).
Definition l2z_hard_product t := policy_multiply t (l2z_hard_gate t).
Definition l2z_hard_word t := policy_multiply (l2z_hard_product t) l2z_sixth.
Definition l2z_hard_room t :=
 Rabs (fp32_word_real t+3)<=policy_overflow /\
 Rabs (fp32_word_real t*fp32_word_real (l2z_hard_gate t))<=policy_overflow /\
 Rabs (fp32_word_real (l2z_hard_product t)*fp32_word_real l2z_sixth)<=policy_overflow.
Definition l2z_hard_bound t E :=
 let g:=fp32_word_real (l2z_hard_gate t) in
 let p:=fp32_word_real (l2z_hard_product t) in
 let r:=fp32_word_real l2z_sixth in
 let e:=E+fp32_u*Rabs (fp32_word_real t+3) in
 let q:=Rabs (fp32_word_real t)*e+Rabs g*E+E*e+fp32_u*Rabs (fp32_word_real t*g)+policy_tiny in
 Rabs p*Rabs (r-1/6)+Rabs r*q+q*Rabs (r-1/6)+fp32_u*Rabs (p*r)+policy_tiny.
Lemma l2z_hard_transport : forall t X E,
 policy_finite t -> l2z_hard_room t -> Rabs (fp32_word_real t-X)<=E ->
 policy_finite (l2z_hard_word t) /\
 Rabs (fp32_word_real (l2z_hard_word t)-l2l_hardswish X)<=l2z_hard_bound t E.
Proof.
 intros t X E TF [R1 [R2 R3]] Close.
 destruct l2l_three_value as [ThF ThV];destruct l2l_six_value as [SF SV];destruct policy_zero_finite as [ZF ZV].
 destruct l2z_sixth_value as [RF _].
 destruct (policy_transport_add_word t l2l_three X E TF ThF ltac:(rewrite ThV;exact R1) Close) as [AF AE].
 rewrite ThV in AE.
 destruct (l2n_clamp_word_real 0%Z l2l_six (policy_add t l2l_three) ZF SF AF ltac:(rewrite ZV,SV;lra)) as [GF GV].
 rewrite ZV,SV in GV;fold (l2z_hard_gate t) in GF,GV.
 assert (GE:Rabs (fp32_word_real (l2z_hard_gate t)-policy_clamp 0 6 (X+3))<=
   E+fp32_u*Rabs (fp32_word_real t+3)).
 { rewrite GV;apply Rle_trans with (2:=AE);apply policy_transport_clamp;lra. }
 destruct (policy_transport_multiply _ _ _ _ _ _ TF GF R2 Close GE) as [PF PE].
 destruct (policy_transport_multiply _ _ _ (1/6) _ _ PF RF R3 PE (Rle_refl _)) as [OF OE].
 split;[exact OF|].
 unfold l2l_hardswish;unfold Rdiv at 1.
 replace (X*policy_clamp 0 6 (X+3)*/6) with (X*policy_clamp 0 6 (X+3)*(1/6)) by (unfold Rdiv;ring).
 exact OE.
Qed.

Theorem l2z60_original : forall n (c bias:nat->Z) k t1 t2 count eps A1 A2 X E gamma beta i,
 (i<n)%nat ->
 (forall j,(j<n)%nat -> l2gn_linear_room (c j) (bias j) (X j) (E j) /\
                         l2gn_swish_room (policy_add (c j) (bias j))) ->
 let z:=fun j=>l2z60_z (c j) (bias j) in
 let Zr:=fun j=>l2z60_swish (X j) (bias j) in
 let Zb:=fun j=>l2z60_swish_bound (c j) (bias j) (E j) in
 let nv:=l2cn_normalized z k t1 t2 count eps i in
 let a:=l2cn52_affine nv gamma beta in
 policy_moments_premises n z k t1 t2 count eps A1 A2 -> l2cn_room z k t1 t2 count eps i ->
 l2gn_affine_room nv gamma beta -> l2z_hard_room a ->
 policy_finite (l2z_hard_word a) /\
 Rabs (fp32_word_real (l2z_hard_word a)-l2l_hardswish (l2gn_affine_exact n Zr gamma beta i))<=
 l2z_hard_bound a (l2gn_affine_bound n z k t1 t2 count eps A1 A2 Zr Zb gamma beta i).
Proof.
 intros n c bias k t1 t2 count eps A1 A2 X E gamma beta i I Each z Zr Zb nv a Prem Room Aff Hard.
 assert (Close:forall j,(j<n)%nat -> Rabs (fp32_word_real (z j)-Zr j)<=Zb j).
 { intros j J;destruct (Each j J) as [B S];exact (proj2 (l2z60_prefix _ _ _ _ B S)). }
 destruct (l2gn_group_affine _ _ _ _ _ _ _ _ _ _ _ _ _ _ I Prem Room Close Aff) as [AF AE].
 exact (l2z_hard_transport _ _ _ AF Hard AE).
Qed.
