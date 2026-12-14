(** End-to-end real-Model bounds for KernelBench Level 2 #36 and #93. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra.
From Flocq.Core Require Import Core.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding
 FloatingErfFunction FloatingErfApproximation PolicyOperations PolicyTransport PolicyActivations PolicySums PolicyChains.
From Kcert.Spec.machine Require Import Tf32PhaseConvContraction Tf32ConvContraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOutput.
From Kcert.Analyses.tf32conv Require Import Tf32ConvDischarge.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics Tf32PhaseConvNumerics Tf32ConvNumerics Tf32ConvExact Tf32PhaseConvExact.
From Kcert.Policies.kernelbench_l2_conv_epilogue Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_32 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_gelu_gemm Require Import ChainPolicy.
Open Scope R_scope.

(** For padding P the Model scatters (i,t) to 2*i+t-P.
    The source reads through the flipped tap and gather padding K-1-P. *)
Lemma l2pg_transposed_axis : forall o i t K P:Z,
 (0<=t<K)%Z ->
 ((o=2*i+t-P)%Z <->
  ((o+(K-1-t)-(K-1-P)) mod 2=0 /\ (o+(K-1-t)-(K-1-P))/2=i)%Z).
Proof.
 intros o i t K P T;split.
 - intros ->;replace (2*i+t-P+(K-1-t)-(K-1-P))%Z with (i*2)%Z by ring.
   rewrite Z.mod_mul,Z.div_mul by lia;auto.
 - intros [R D];pose proof (Z.div_mod (o+(K-1-t)-(K-1-P)) 2 ltac:(lia));lia.
Qed.

Definition l2pg_conv_bound s w x b c p :=
 tg_exact_factor (tq_terms s)*tq_magnitude s w x b c p+bpow radix2 (-60).
Definition l2pg_bias_bound v bias E :=
 E+fp32_u*Rabs (fp32_word_real v+fp32_word_real bias).

(** #36 reads channel c at pixel h*width+q. The source's first finite
    operand replaces +Inf, and its unit scale is exact on finite words. *)
Definition l2pg36_channel v bias := policy_multiply (policy_add v bias) policy_one.
Definition l2pg36_minimum n (v bias:nat->Z) :=
 l2_min_fold_word n (fun c=>l2pg36_channel (v c) (bias c)).
Definition l2pg36_sum H (v:nat->Z) :=
 policy_fold (fun h acc=>policy_add acc (v h)) 0%Z H.
Definition l2pg36_sum_bound H (Y:nat->R) beta :=
 ((1+fp32_u)^H-1)*policy_sum H Y+INR H*(1+fp32_u)^H*beta.
Definition l2pg36_word summed bias := policy_add (l2_gelu_word summed) bias.
Definition l2pg36_bound summed bias E :=
 13/10*E+l2_gelu_own (fp32_word_real summed)+
 fp32_u*Rabs (fp32_word_real (l2_gelu_word summed)+fp32_word_real bias).
Definition l2pg36_real s w x b p n (bias:nat->Z) :=
 policy_min_fold n (fun c=>tq_exact s w x b c p+fp32_word_real (bias c)).

Lemma l2pg36_minimum_error : forall s w x b p n (v bias:nat->Z) beta,
 (tq_terms s<=4096)%nat -> tc_words_valid w -> tc_words_valid x ->
 tc_words_small w -> tc_words_small x ->
 (forall c,(c<=n)%nat ->
   tc_output_related (tq_output_budget s w x b c p) (tq_source_chain s w x b c p) (v c) /\
   policy_finite (bias c) /\
   Rabs (fp32_word_real (v c)+fp32_word_real (bias c))<=policy_overflow /\
   Rabs (fp32_word_real (policy_add (v c) (bias c)))<=policy_overflow /\
   l2pg_bias_bound (v c) (bias c) (l2pg_conv_bound s w x b c p)<=beta) ->
 policy_finite (l2pg36_minimum n v bias) /\
 Rabs (fp32_word_real (l2pg36_minimum n v bias)-l2pg36_real s w x b p n bias)<=beta.
Proof.
 intros s w x b p n v bias beta K WV XV WS XS Premise.
 assert (Channel: forall c,(c<=n)%nat ->
    policy_finite (l2pg36_channel (v c) (bias c)) /\
    Rabs (fp32_word_real (l2pg36_channel (v c) (bias c))-
      (tq_exact s w x b c p+fp32_word_real (bias c)))<=beta).
 { intros c C;destruct (Premise c C) as [Rel [BF [Room [Unit Bound]]]].
   destruct (tq_published_exact _ _ _ _ _ _ _ K WV XV WS XS Rel) as [VF VE].
   destruct (policy_transport_add_word _ _ _ _ VF BF Room VE) as [AF AE].
   destruct (policy_multiply_one _ AF Unit) as [F V].
   unfold l2pg36_channel;split;[exact F|rewrite V].
   unfold l2pg_bias_bound,l2pg_conv_bound in Bound;lra. }
 unfold l2pg36_minimum,l2pg36_real.
 destruct (l2_min_fold_word_real n (fun c=>l2pg36_channel (v c) (bias c))
   ltac:(intros c C;exact (proj1 (Channel c C)))) as [F V].
 split;[exact F|rewrite V;apply policy_transport_min_fold;intros c C;exact (proj2 (Channel c C))].
Qed.

Theorem l2pg36_original : forall s w x b q width H n (v:nat->nat->Z) (bias:nat->Z) extra Y beta,
 (tq_terms s<=4096)%nat -> tc_words_valid w -> tc_words_valid x ->
 tc_words_small w -> tc_words_small x -> 0<=beta ->
 (forall h c,(h<H)%nat -> (c<=n)%nat ->
   let p:=(h*width+q)%nat in
   tc_output_related (tq_output_budget s w x b c p) (tq_source_chain s w x b c p) (v h c) /\
   policy_finite (bias c) /\
   Rabs (fp32_word_real (v h c)+fp32_word_real (bias c))<=policy_overflow /\
   Rabs (fp32_word_real (policy_add (v h c) (bias c)))<=policy_overflow /\
   l2pg_bias_bound (v h c) (bias c) (l2pg_conv_bound s w x b c p)<=beta) ->
 (forall h,(h<H)%nat -> Rabs (l2pg36_real s w x b (h*width+q)%nat n bias)<=Y h) ->
 (1+fp32_u)^H*policy_sum H Y+(INR H+1)*(1+fp32_u)^H*beta<=policy_overflow ->
 let summed:=l2pg36_sum H (fun h=>l2pg36_minimum n (v h) bias) in
 policy_finite extra ->
 Rabs (fp32_word_real summed)<=bpow radix2 60 ->
 Rabs (fp32_word_real (l2_gelu_word summed)+fp32_word_real extra)<=policy_overflow ->
 policy_finite (l2pg36_word summed extra) /\
 Rabs (fp32_word_real (l2pg36_word summed extra)-
    (policy_gelu_erf (policy_sum H
     (fun h=>l2pg36_real s w x b (h*width+q)%nat n bias))+fp32_word_real extra))<=
 l2pg36_bound summed extra (l2pg36_sum_bound H Y beta).
Proof.
 intros s w x b q width H n v bias extra Y beta K WV XV WS XS B P R Room.
 set (m:=fun h=>l2pg36_minimum n (v h) bias).
 set (real:=fun h=>l2pg36_real s w x b (h*width+q)%nat n bias) in *.
 intros summed EF Gelu Add.
 assert (Min:forall h,(h<H)%nat ->
   policy_finite (m h) /\ Rabs (fp32_word_real (m h)-real h)<=beta).
 { intros h I;unfold m,real;apply l2pg36_minimum_error;try assumption.
   intros c C;exact (P h c I C). }
 assert (SumRoom:(1+fp32_u)^H*(1+0)*policy_sum H Y+
   (INR H+1)*(1+fp32_u)^H*beta<=policy_overflow)
   by (rewrite Rplus_0_r,Rmult_1_r;exact Room).
 destruct (policy_add_fold_error m real Y 0 beta H ltac:(lra) B
   ltac:(intros h I;exact (proj1 (Min h I))) R
   ltac:(intros h I;rewrite Rmult_0_l,Rplus_0_l;exact (proj2 (Min h I))) SumRoom) as [SF SE].
 rewrite Rplus_0_r,Rmult_1_r in SE.
 change (policy_finite summed) in SF.
 change (Rabs (fp32_word_real summed-policy_sum H real)<=l2pg36_sum_bound H Y beta) in SE.
 destruct (l2_gelu_transport _ _ _ SF Gelu SE) as [GF GE].
 destruct (policy_transport_add_word _ _ _ _ GF EF Add GE) as [OF OE].
 unfold l2pg36_word,l2pg36_bound;split;[exact OF|lra].
Qed.

(** A sharper certificate for a caller whose exact reduced sum is in
    the negative tail and whose declared GELU word is zero. The general
    pipeline still computes all convolutions and reductions. *)
Theorem l2pg36_zero_activation_tail : forall activated bias X,
 policy_finite activated -> policy_finite bias ->
 fp32_word_real activated=0 ->
 Rabs (fp32_word_real bias)<=policy_overflow ->
 X<= -6 ->
 policy_finite (policy_add activated bias) /\
 Rabs (fp32_word_real (policy_add activated bias)-(policy_gelu_erf X+fp32_word_real bias))<=
 Rabs X/67108864.
Proof.
 intros activated bias X GF BF Zero Room Tail.
 destruct (policy_add_zero_left _ _ GF BF Zero Room) as [F V].
 destruct policy_sqrt2 as [Sq Low].
 assert (High:sqrt 2<=3/2) by nra.
 assert (Arg:4<=(-X)/sqrt 2).
 { apply (Rmult_le_reg_r (sqrt 2));[lra|].
   unfold Rdiv;rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra;lra. }
 pose proof (erf_tail_approximation _ Arg) as Erf.
 replace ((-X)/sqrt 2) with (-(X/sqrt 2)) in Erf by (unfold Rdiv;ring).
 rewrite erf_odd in Erf.
 split;[exact F|rewrite V].
 replace (fp32_word_real bias-(policy_gelu_erf X+fp32_word_real bias)) with (-policy_gelu_erf X) by ring.
 rewrite Rabs_Ropp;unfold policy_gelu_erf;rewrite Rabs_mult.
 replace (1+erf (X/sqrt 2)) with (1- -erf (X/sqrt 2)) by ring.
 replace (Rabs (X/2)) with (Rabs X/2)
   by (unfold Rdiv;rewrite Rabs_mult,(Rabs_pos_eq (/2)) by lra;reflexivity).
 assert (Rabs X/2*Rabs (1- -erf (X/sqrt 2))<=Rabs X/2*/33554432)
   by (apply Rmult_le_compat_l;[pose proof (Rabs_pos X);lra|exact Erf]).
 lra.
Qed.

Theorem l2pg36_saturated_tail : forall summed bias X,
 policy_finite (l2_gelu_word summed) -> policy_finite bias ->
 fp32_word_real (l2_gelu_word summed)=0 ->
 Rabs (fp32_word_real bias)<=policy_overflow ->
 X<= -6 ->
 policy_finite (l2pg36_word summed bias) /\
 Rabs (fp32_word_real (l2pg36_word summed bias)-(policy_gelu_erf X+fp32_word_real bias))<=
 Rabs X/67108864.
Proof. intros;apply l2pg36_zero_activation_tail;assumption. Qed.

(** #93 uses a pointwise minimum with +0, after the channel bias and +1/2. *)
Definition l2pg93_half v bias := policy_add (policy_add v bias) l2_half.
Definition l2pg93_min v bias := l2_min_word 0%Z (l2pg93_half v bias).
Definition l2pg93_word v bias := policy_multiply (l2_gelu_word (l2pg93_min v bias)) l2_two.
Definition l2pg93_exact X bias := policy_gelu_erf (Rmin (X+fp32_word_real bias+1/2) 0)*2.
Definition l2pg93_bound v bias E :=
 let a:=l2pg93_min v bias in
 let e:=l2pg_bias_bound v bias E+fp32_u*Rabs (fp32_word_real (policy_add v bias)+1/2) in
 2*(13/10*e+l2_gelu_own (fp32_word_real a))+
 fp32_u*Rabs (fp32_word_real (l2_gelu_word a)*2)+policy_tiny.
Definition l2pg93_room v bias :=
 policy_finite bias /\
 Rabs (fp32_word_real v+fp32_word_real bias)<=policy_overflow /\
 Rabs (fp32_word_real (policy_add v bias)+1/2)<=policy_overflow /\
 Rabs (fp32_word_real (l2pg93_min v bias))<=bpow radix2 60 /\
 Rabs (fp32_word_real (l2_gelu_word (l2pg93_min v bias))*2)<=policy_overflow.

Lemma l2pg93_tail : forall v bias X E,
 policy_finite v -> l2pg93_room v bias -> Rabs (fp32_word_real v-X)<=E ->
 policy_finite (l2pg93_word v bias) /\
 Rabs (fp32_word_real (l2pg93_word v bias)-l2pg93_exact X bias)<=l2pg93_bound v bias E.
Proof.
 intros v bias X E VF [BF [Bias [Half [Gelu Scale]]]] Close.
 destruct l2_half_value as [HF HV];destruct l2_two_value as [TF TV].
 destruct policy_zero_finite as [ZF ZV].
 destruct (policy_transport_add_word _ _ _ _ VF BF Bias Close) as [AF AE].
 destruct (policy_transport_add_word _ l2_half _ _ AF HF ltac:(rewrite HV;exact Half) AE) as [BF' BE].
 rewrite HV in BE.
 destruct (l2_min_word_real 0%Z _ ZF BF') as [MF MV].
 assert (ME:Rabs (fp32_word_real (l2pg93_min v bias)-Rmin (X+fp32_word_real bias+1/2) 0)<=
  l2pg_bias_bound v bias E+fp32_u*Rabs (fp32_word_real (policy_add v bias)+1/2)).
 { unfold l2pg93_min,l2pg93_half,l2pg_bias_bound;rewrite MV,ZV.
   apply policy_transport_min_constant;exact BE. }
 destruct (l2_gelu_transport _ _ _ MF Gelu ME) as [GF GE].
 destruct (policy_transport_scale _ l2_two _ _ GF TF ltac:(rewrite TV;exact Scale) GE) as [OF OE].
 rewrite TV,(Rabs_pos_eq 2) in OE by lra.
 exact (conj OF OE).
Qed.

Theorem l2pg93_original : forall s w x b oc p v bias,
 (tq_terms s<=4096)%nat -> tc_words_valid w -> tc_words_valid x ->
 tc_words_small w -> tc_words_small x ->
 tc_output_related (tq_output_budget s w x b oc p) (tq_source_chain s w x b oc p) v ->
 l2pg93_room v bias ->
 policy_finite (l2pg93_word v bias) /\
 Rabs (fp32_word_real (l2pg93_word v bias)-l2pg93_exact (tq_exact s w x b oc p) bias)<=
 l2pg93_bound v bias (l2pg_conv_bound s w x b oc p).
Proof.
 intros s w x b oc p v bias K WV XV WS XS Rel Room.
 destruct (tq_published_exact _ _ _ _ _ _ _ K WV XV WS XS Rel) as [F E].
 exact (l2pg93_tail _ _ _ _ F Room E).
Qed.
