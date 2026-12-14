(** Activation chains #29/#81/#95, using the existing word bounds. The
    entry word may come from ordered FP32 GEMM or registered split-TF32.
    [l2a_ordered_bias] and [l2a_split_bias] supply the original linear Model
    envelope; the three chain theorems compose it through the activations. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lists.List Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingExpInput FloatingApproxRounding PolicySums PolicyOperations PolicyChains
 PolicyTransport PolicyActivations.
From Kcert.Spec.machine Require Import OrderedTileGemm SplitTf32Gemm Tf32MmaContraction Tf32ConvContraction.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Analyses.tf32mma Require Import Tf32MmaTerms Tf32MmaOutput.
From Kcert.Analyses.split_tf32 Require Import SplitTf32Output.
From Kcert.Analyses.numerics Require Import Tf32ConvNumerics SplitTf32Policy.
From Kcert.Policies.kernelbench_split_tf32 Require Import NumericalPolicy.
From Kcert.Policies.kernelbench_l2_conv_epilogue Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_8 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_65 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_sigmoid_gemm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_gelu_gemm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_82 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_tconv Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_lse_gemm Require Import ChainPolicy.
Open Scope R_scope.

Definition l2a_mish_own (v:Z) : R :=
 let e:=policy_exp v in let s:=l2g_log1p e in
 l2g_mish_own (fp32_word_real v) (fp32_word_real e) (fp32_word_real s) (fp32_word_real (l2_tanh_word s)).
Theorem l2a_mish_error : forall v X E,policy_finite v -> Rabs (fp32_word_real v)<=80 ->
 Rabs (fp32_word_real v-X)<=E -> policy_finite (l2g_mish_word v) /\
 Rabs (fp32_word_real (l2g_mish_word v)-policy_mish X)<=8/5*E+l2a_mish_own v.
Proof.
 intros v X E V Room Close.
 destruct (l2g_mish_word_error v V Room) as [MF [_ M]].
 split;[exact MF|].
 apply (policy_activation_transport policy_mish (8/5) _ X (fp32_word_real v) E (l2a_mish_own v));
 [lra|exact policy_mish_lipschitz|exact Close|exact M].
Qed.

Definition l2a_swish (v:Z) : Z := policy_multiply v (l2_sigmoid_word v).
Definition l2a_swish_bound (v:Z) E : R :=
 Rabs (fp32_word_real v)*(E/4+l2_sigmoid_own)+Rabs (fp32_word_real (l2_sigmoid_word v))*E+
 E*(E/4+l2_sigmoid_own)+fp32_u*Rabs (fp32_word_real v*fp32_word_real (l2_sigmoid_word v))+policy_tiny.
Theorem l2a_swish_error : forall v X E,policy_finite v ->
 Rabs (fp32_word_real v)<=policy_overflow ->
 Rabs (fp32_word_real v*fp32_word_real (l2_sigmoid_word v))<=policy_overflow ->
 Rabs (fp32_word_real v-X)<=E -> policy_finite (l2a_swish v) /\
 Rabs (fp32_word_real (l2a_swish v)-X*policy_sigmoid X)<=l2a_swish_bound v E.
Proof.
 intros v X E V Room Product Close.
 destruct (l2_sigmoid_transport v X E V Room Close) as [SF S].
 exact (policy_transport_multiply _ _ _ _ _ _ V SF Product Close S).
Qed.

Theorem l2a_tanh_error : forall v X E,policy_finite v -> Rabs (fp32_word_real v)<=bpow radix2 60 ->
 Rabs (fp32_word_real v-X)<=E -> policy_finite (l2_tanh_word v) /\
 Rabs (fp32_word_real (l2_tanh_word v)-tanh X)<=E+l2_tanh_own (fp32_word_real v).
Proof.
 intros v X E V Room Close.
 destruct (l2_tanh_word_error v V Room) as [TF T].
 split;[exact TF|].
 replace (E+l2_tanh_own (fp32_word_real v)) with (1*E+l2_tanh_own (fp32_word_real v)) by ring.
 exact (policy_activation_transport tanh 1 _ X (fp32_word_real v) E _ ltac:(lra) policy_tanh_lipschitz Close T).
Qed.

Definition l2a_clamp (v:Z) : Z := l2g_hardtanh_word l2t_m1 policy_one v.
Definition l2a_real_clamp X : R := policy_clamp (-1) 1 X.
Lemma l2a_clamp_error : forall v X E,policy_finite v -> Rabs (fp32_word_real v-X)<=E ->
 policy_finite (l2a_clamp v) /\ Rabs (fp32_word_real (l2a_clamp v)-l2a_real_clamp X)<=E.
Proof.
 intros v X E V Close;destruct l2t_m1_value as [MF MV];destruct policy_one_finite as [OF OV].
 destruct (l2g_hardtanh_real l2t_m1 policy_one v MF OF V ltac:(rewrite MV,OV;lra)) as [CF C].
 split;[exact CF|unfold l2a_clamp,l2a_real_clamp;rewrite C,MV,OV;apply policy_transport_clamp,Close].
Qed.

Definition l2a29_out v := l2g_mish_word (l2g_mish_word v).
Definition l2a29_bound v E := 8/5*(8/5*E+l2a_mish_own v)+l2a_mish_own (l2g_mish_word v).
Theorem l2a29_chain_error : forall v X E,policy_finite v -> Rabs (fp32_word_real v)<=80 ->
 Rabs (fp32_word_real (l2g_mish_word v))<=80 -> Rabs (fp32_word_real v-X)<=E ->
 policy_finite (l2a29_out v) /\ Rabs (fp32_word_real (l2a29_out v)-policy_mish (policy_mish X))<=l2a29_bound v E.
Proof.
 intros v X E V R1 R2 Close.
 destruct (l2a_mish_error v X E V R1 Close) as [MF M].
 exact (l2a_mish_error _ _ _ MF R2 M).
Qed.

Definition l2a81_div v := policy_divide (l2a_swish v) l2_two.
Definition l2a81_clamp v := l2a_clamp (l2a81_div v).
Definition l2a81_out v := l2a_clamp (l2_tanh_word (l2a81_clamp v)).
Definition l2a81_bound v E := l2a_swish_bound v E/2+
 fp32_u*Rabs (fp32_word_real (l2a_swish v)/2)+policy_tiny+l2_tanh_own (fp32_word_real (l2a81_clamp v)).
Theorem l2a81_chain_error : forall v X E,policy_finite v ->
 Rabs (fp32_word_real v)<=policy_overflow ->
 Rabs (fp32_word_real v*fp32_word_real (l2_sigmoid_word v))<=policy_overflow ->
 Rabs (fp32_word_real (l2a_swish v)/2)<=policy_overflow ->
 Rabs (fp32_word_real (l2a81_clamp v))<=bpow radix2 60 ->
 Rabs (fp32_word_real v-X)<=E -> policy_finite (l2a81_out v) /\
 Rabs (fp32_word_real (l2a81_out v)-l2a_real_clamp (tanh (l2a_real_clamp (X*policy_sigmoid X/2))))<=l2a81_bound v E.
Proof.
 intros v X E V R1 R2 R3 R4 Close.
 destruct (l2a_swish_error v X E V R1 R2 Close) as [SF S].
 destruct l2_two_value as [TF TV].
 destruct (policy_transport_divide _ l2_two _ _ SF TF ltac:(rewrite TV;lra) ltac:(rewrite TV;exact R3) S) as [DF D].
 rewrite TV,(Rabs_pos_eq 2) in D by lra.
 destruct (l2a_clamp_error _ _ _ DF D) as [CF C].
 destruct (l2a_tanh_error _ _ _ CF R4 C) as [HF H].
 exact (l2a_clamp_error _ _ _ HF H).
Qed.

Definition l2a95_add v a := policy_add v a.
Definition l2a95_swish v a := l2a_swish (l2a95_add v a).
Definition l2a95_tanh v a := l2_tanh_word (l2a95_swish v a).
Definition l2a95_out v a := l2a_clamp (l2_gelu_word (l2a95_tanh v a)).
Definition l2a95_added_bound v a E := E+fp32_u*Rabs (fp32_word_real v+fp32_word_real a).
Definition l2a95_bound v a E := 13/10*(l2a_swish_bound (l2a95_add v a) (l2a95_added_bound v a E)+
 l2_tanh_own (fp32_word_real (l2a95_swish v a)))+l2_gelu_own (fp32_word_real (l2a95_tanh v a)).
Theorem l2a95_chain_error : forall v a X E,policy_finite v -> policy_finite a ->
 Rabs (fp32_word_real v+fp32_word_real a)<=policy_overflow ->
 Rabs (fp32_word_real (l2a95_add v a))<=policy_overflow ->
 Rabs (fp32_word_real (l2a95_add v a)*fp32_word_real (l2_sigmoid_word (l2a95_add v a)))<=policy_overflow ->
 Rabs (fp32_word_real (l2a95_swish v a))<=bpow radix2 60 ->
 Rabs (fp32_word_real (l2a95_tanh v a))<=bpow radix2 60 ->
 Rabs (fp32_word_real v-X)<=E -> policy_finite (l2a95_out v a) /\
 Rabs (fp32_word_real (l2a95_out v a)-l2a_real_clamp
  (policy_gelu_erf (tanh ((X+fp32_word_real a)*policy_sigmoid (X+fp32_word_real a)))))<=l2a95_bound v a E.
Proof.
 intros v a X E V A R1 R2 R3 R4 R5 Close.
 destruct (policy_transport_add_word v a X E V A R1 Close) as [AF Add].
 destruct (l2a_swish_error _ _ _ AF R2 R3 Add) as [SF S].
 destruct (l2a_tanh_error _ _ _ SF R4 S) as [TF T].
 destruct (l2_gelu_transport _ _ _ TF R5 T) as [GF G].
 exact (l2a_clamp_error _ _ _ GF G).
Qed.

(** The two registered contraction choices supply the linear entry envelope. *)
Theorem l2a_ordered_bias : forall a b K bias,
 (forall k,(k<K)%nat -> policy_finite (a k) /\ policy_finite (b k)) -> policy_finite bias -> l2_linear_room a b K bias ->
 policy_finite (l2_linear a b K bias) /\
 Rabs (fp32_word_real (l2_linear a b K bias)-l2_linear_exact a b K bias)<=l2_linear_envelope a b K bias.
Proof. exact l2_linear_error. Qed.

Theorem l2a_split_bias : forall s t A B kact tile rho gam native value bias,
 sg_shape_validb s=true -> sg_tile_validb s t=true -> tc_words_valid A -> tc_words_valid B ->
 sg_words_split_ok A -> sg_words_split_ok B ->
 sg_guardb s t A B kact tile=true -> (rho<gt_bm t)%nat -> (gam<gt_bn t)%nat -> (kact<=sg_kact_limit)%nat ->
 a100_mma_tf32_numerical_conformance native ->
 sg_native_chain native s t A B kact tile (16*(rho/16)) (8*(gam/8)) (rho mod 16) (gam mod 8)
   (seq 0 (sg_instructions kact)) 0 value ->
 policy_finite bias -> Rabs (fp32_word_real value+fp32_word_real bias)<=policy_overflow ->
 let r:=(gt_row_base s t tile+rho)%nat in let c:=(gt_col_base s t tile+gam)%nat in
 policy_finite (policy_add value bias) /\
 Rabs (fp32_word_real (policy_add value bias)-(sg_exact s A B kact r c+fp32_word_real bias))<=
 stp_alpha kact*stp_abs s A B kact r c+stp_beta kact+fp32_u*Rabs (fp32_word_real value+fp32_word_real bias).
Proof.
 intros s t A B kact tile rho gam native value bias Shape Tile AV BV AS BS Guard Rho Gam Limit Device Chain Bias Room r c.
 destruct (stp_guarded_envelope s t A B kact tile rho gam native value Shape Tile AV BV AS BS Guard Rho Gam Limit Device Chain)
  as [VF V].
 exact (policy_transport_add_word _ bias _ _ VF Bias Room V).
Qed.

(** Complete linear-plus-activation forms, parameterized by the contraction's
    proved envelope. X is the exact real dot product of the caller words. *)
Definition l2a_biased_bound c bias E := E+fp32_u*Rabs (fp32_word_real c+fp32_word_real bias).
Theorem l2a29_original : forall c bias X E,policy_finite c -> policy_finite bias ->
 Rabs (fp32_word_real c+fp32_word_real bias)<=policy_overflow ->
 Rabs (fp32_word_real (policy_add c bias))<=80 ->
 Rabs (fp32_word_real (l2g_mish_word (policy_add c bias)))<=80 -> Rabs (fp32_word_real c-X)<=E ->
 policy_finite (l2a29_out (policy_add c bias)) /\
 Rabs (fp32_word_real (l2a29_out (policy_add c bias))-policy_mish (policy_mish (X+fp32_word_real bias)))<=
 l2a29_bound (policy_add c bias) (l2a_biased_bound c bias E).
Proof.
 intros c bias X E C B Room R1 R2 Close.
 destruct (policy_transport_add_word c bias X E C B Room Close) as [VF V].
 exact (l2a29_chain_error _ _ _ VF R1 R2 V).
Qed.
Theorem l2a81_original : forall c bias X E,policy_finite c -> policy_finite bias ->
 Rabs (fp32_word_real c+fp32_word_real bias)<=policy_overflow ->
 Rabs (fp32_word_real (policy_add c bias))<=policy_overflow ->
 Rabs (fp32_word_real (policy_add c bias)*fp32_word_real (l2_sigmoid_word (policy_add c bias)))<=policy_overflow ->
 Rabs (fp32_word_real (l2a_swish (policy_add c bias))/2)<=policy_overflow ->
 Rabs (fp32_word_real (l2a81_clamp (policy_add c bias)))<=bpow radix2 60 -> Rabs (fp32_word_real c-X)<=E ->
 policy_finite (l2a81_out (policy_add c bias)) /\
 Rabs (fp32_word_real (l2a81_out (policy_add c bias))-l2a_real_clamp
  (tanh (l2a_real_clamp ((X+fp32_word_real bias)*policy_sigmoid (X+fp32_word_real bias)/2))))<=
 l2a81_bound (policy_add c bias) (l2a_biased_bound c bias E).
Proof.
 intros c bias X E C B Room R1 R2 R3 R4 Close.
 destruct (policy_transport_add_word c bias X E C B Room Close) as [VF V].
 exact (l2a81_chain_error _ _ _ VF R1 R2 R3 R4 V).
Qed.
Theorem l2a95_original : forall c bias a X E,policy_finite c -> policy_finite bias -> policy_finite a ->
 Rabs (fp32_word_real c+fp32_word_real bias)<=policy_overflow ->
 Rabs (fp32_word_real (policy_add c bias)+fp32_word_real a)<=policy_overflow ->
 Rabs (fp32_word_real (l2a95_add (policy_add c bias) a))<=policy_overflow ->
 Rabs (fp32_word_real (l2a95_add (policy_add c bias) a)*fp32_word_real (l2_sigmoid_word (l2a95_add (policy_add c bias) a)))<=policy_overflow ->
 Rabs (fp32_word_real (l2a95_swish (policy_add c bias) a))<=bpow radix2 60 ->
 Rabs (fp32_word_real (l2a95_tanh (policy_add c bias) a))<=bpow radix2 60 -> Rabs (fp32_word_real c-X)<=E ->
 policy_finite (l2a95_out (policy_add c bias) a) /\
 Rabs (fp32_word_real (l2a95_out (policy_add c bias) a)-l2a_real_clamp
  (policy_gelu_erf (tanh ((X+fp32_word_real bias+fp32_word_real a)*policy_sigmoid (X+fp32_word_real bias+fp32_word_real a)))))<=
 l2a95_bound (policy_add c bias) a (l2a_biased_bound c bias E).
Proof.
 intros c bias a X E C B A Room R1 R2 R3 R4 R5 Close.
 destruct (policy_transport_add_word c bias X E C B Room Close) as [VF V].
 exact (l2a95_chain_error _ _ _ _ VF A R1 R2 R3 R4 R5 V).
Qed.
