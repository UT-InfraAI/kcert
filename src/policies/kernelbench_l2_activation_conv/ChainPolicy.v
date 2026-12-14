(** Existing-pass convolution activation chains #4/#35/#46. Layout exchange is
    exact in the reals; the stage-to-word links are checked independently. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lists.List Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingExpInput FloatingApproxRounding
 FloatingExpApproxBound PolicySums PolicyOperations PolicyChains PolicyTransport PolicyActivations.
From Kcert.Spec.machine Require Import Tf32ConvContraction Tf32MmaContraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOutput.
From Kcert.Analyses.tf32conv Require Import Tf32ConvDischarge.
From Kcert.Analyses.numerics Require Import Tf32ConvExact.
From Kcert.Policies.kernelbench_l2_gelu_gemm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_lse_gemm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_activation_gemm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_norm_chain Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_lse_conv Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_conv_epilogue Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_8 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_82 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_65 Require Import ChainPolicy.
Open Scope R_scope.

(** NHWC/KRSC change (channel,tap) to (tap,channel), preserving exact products. *)
Theorem l2ac_term_exchange : forall C T (f:nat->nat->R),(0<C)%nat ->
 policy_sum (T*C) (fun k=>f (k mod C)%nat (k/C)%nat)=
 policy_sum C (fun c=>policy_sum T (fun t=>f c t)).
Proof.
 intros C T f CP;rewrite policy_sum_split.
 transitivity (policy_sum T (fun t=>policy_sum C (fun c=>f c t))).
 - apply policy_sum_ext;intros t TT;apply policy_sum_ext;intros c CC.
   rewrite Nat.add_mod by lia;rewrite Nat.mod_mul by lia;rewrite (Nat.mod_small c C CC).
   rewrite Nat.add_0_l,(Nat.mod_small c C CC).
   rewrite Nat.div_add_l by lia;rewrite Nat.div_small by lia;rewrite Nat.add_0_r;reflexivity.
 - apply policy_sum_swap.
Qed.

Definition l2ac_nhwc (x:nat->nat->nat->nat->Z) C b h q := x b (q mod C)%nat h (q/C)%nat.
Definition l2ac_krsc (w:nat->nat->nat->nat->Z) C o kh q := w o (q mod C)%nat kh (q/C)%nat.
Theorem l2ac_nhwc_word : forall x C b h p c,(0<C)%nat -> (c<C)%nat ->
 l2ac_nhwc x C b h (p*C+c)%nat=x b c h p.
Proof.
 intros x C b h p c CP CC;unfold l2ac_nhwc.
 rewrite Nat.add_mod by lia;rewrite Nat.mod_mul by lia;rewrite (Nat.mod_small c C CC).
   rewrite Nat.add_0_l,(Nat.mod_small c C CC).
 rewrite Nat.div_add_l by lia;rewrite Nat.div_small by lia;rewrite Nat.add_0_r;reflexivity.
Qed.
Theorem l2ac_krsc_word : forall w C o kh kw c,(0<C)%nat -> (c<C)%nat ->
 l2ac_krsc w C o kh (kw*C+c)%nat=w o c kh kw.
Proof. exact l2ac_nhwc_word. Qed.

(** Linear addresses of the exact transpose/gather sources. *)
Theorem l2ac_copy_input_address : forall B C H W h w c,
 (0<H)%nat -> (0<W)%nat -> (h<H)%nat -> (w<W)%nat ->
 let r:=(B*(H*W)+(h*W+w))%nat in
 ((r/(H*W))*C*(H*W)+c*(H*W)+r mod (H*W))%nat=(((B*C+c)*H+h)*W+w)%nat.
Proof.
 intros B C H W h w c HP WP HH WW r;unfold r.
 assert (PP:(0<H*W)%nat) by nia.
 assert (L:(h*W+w<H*W)%nat) by nia.
 rewrite Nat.div_add_l by lia;rewrite (Nat.div_small (h*W+w) (H*W) L),Nat.add_0_r.
 rewrite Nat.add_mod by lia;rewrite Nat.mod_mul by lia.
 rewrite (Nat.mod_small (h*W+w) (H*W) L),Nat.add_0_l,(Nat.mod_small (h*W+w) (H*W) L);nia.
Qed.
Theorem l2ac_flattened_input_address : forall b H W C oh ow kh kw c,
 ((b*H+oh+kh)*(W*C)+(ow*C+kw*C+c))%nat=
 (((b*H+(oh+kh))*W+(ow+kw))*C+c)%nat.
Proof. intros;nia. Qed.
Theorem l2ac_copy_weight_address : forall C T o t c,
 (0<C)%nat -> (0<T)%nat -> (t<T)%nat -> (c<C)%nat ->
 let q:=((o*T+t)*C+c)%nat in
 (((q/(T*C))*C+q mod C)*T+(q/C) mod T)%nat=((o*C+c)*T+t)%nat.
Proof.
 intros C T o t c CP TP TT CC q.
 assert (QC:(q mod C=c)%nat).
 { unfold q;rewrite Nat.add_mod by lia;rewrite Nat.mod_mul by lia.
   rewrite (Nat.mod_small c C CC),Nat.add_0_l,(Nat.mod_small c C CC);reflexivity. }
 assert (QD:(q/C=o*T+t)%nat).
 { unfold q;rewrite Nat.div_add_l by lia;rewrite (Nat.div_small c C CC),Nat.add_0_r;reflexivity. }
 assert (QT:(q/(T*C)=o)%nat).
 { unfold q;replace ((o*T+t)*C+c)%nat with (o*(T*C)+(t*C+c))%nat by nia.
   rewrite Nat.div_add_l by nia;rewrite Nat.div_small by nia;lia. }
 rewrite QC,QD,QT.
 rewrite Nat.add_mod by lia;rewrite Nat.mod_mul by lia.
 rewrite (Nat.mod_small t T TT),Nat.add_0_l,(Nat.mod_small t T TT);reflexivity.
Qed.

(** The registered TF32 stage supplies the contraction envelope, unchanged. *)
Theorem l2ac_conv_entry : forall s w x b oc p y,(tg_terms s<=4096)%nat ->
 tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x -> l2n_conv_related s w x b oc p y ->
 (forall i,policy_finite (y i)) /\ policy_envelope (l2n_real y) (l2n_conv_exact s w x b oc p) (l2n_conv_envelope s w x b oc p).
Proof. exact l2n_conv_stage. Qed.

Theorem l2ac4_original : forall c bias X E,policy_finite c -> policy_finite bias ->
 Rabs (fp32_word_real c+fp32_word_real bias)<=policy_overflow ->
 Rabs (fp32_word_real (policy_add c bias))<=80 ->
 Rabs (fp32_word_real (l2g_mish_word (policy_add c bias)))<=80 -> Rabs (fp32_word_real c-X)<=E ->
 policy_finite (l2a29_out (policy_add c bias)) /\
 Rabs (fp32_word_real (l2a29_out (policy_add c bias))-policy_mish (policy_mish (X+fp32_word_real bias)))<=
 l2a29_bound (policy_add c bias) (l2a_biased_bound c bias E).
Proof. exact l2a29_original. Qed.

Definition l2ac_shift c bias a := policy_subtract (policy_add c bias) a.
Definition l2ac_shift_bound c bias a E :=
 E+fp32_u*Rabs (fp32_word_real c+fp32_word_real bias)+
 fp32_u*Rabs (fp32_word_real (policy_add c bias)-fp32_word_real a).
Theorem l2ac_shift_error : forall c bias a X E,policy_finite c -> policy_finite bias -> policy_finite a ->
 Rabs (fp32_word_real c+fp32_word_real bias)<=policy_overflow ->
 Rabs (fp32_word_real (policy_add c bias)-fp32_word_real a)<=policy_overflow ->
 Rabs (fp32_word_real c-X)<=E -> policy_finite (l2ac_shift c bias a) /\
 Rabs (fp32_word_real (l2ac_shift c bias a)-(X+fp32_word_real bias-fp32_word_real a))<=l2ac_shift_bound c bias a E.
Proof.
 intros c bias a X E C B A R1 R2 Close.
 destruct (policy_transport_add_word c bias X E C B R1 Close) as [AF Add].
 exact (l2_transport_subtract_word _ a _ _ AF A R2 Add).
Qed.

Definition l2ac35_lane c bias a := l2l_hardswish_word (l2ac_shift c bias a).
Definition l2ac35_bound c bias a E := l2l_hardswish_carry (l2ac_shift c bias a) (l2ac_shift_bound c bias a E).
Theorem l2ac35_lane_error : forall c bias a X E,policy_finite c -> policy_finite bias -> policy_finite a ->
 Rabs (fp32_word_real c+fp32_word_real bias)<=policy_overflow ->
 Rabs (fp32_word_real (policy_add c bias)-fp32_word_real a)<=policy_overflow ->
 l2l_hardswish_room (l2ac_shift c bias a) -> Rabs (fp32_word_real c-X)<=E ->
 policy_finite (l2ac35_lane c bias a) /\
 Rabs (fp32_word_real (l2ac35_lane c bias a)-l2l_hardswish (X+fp32_word_real bias-fp32_word_real a))<=l2ac35_bound c bias a E.
Proof.
 intros c bias a X E C B A R1 R2 R3 Close.
 destruct (l2ac_shift_error _ _ _ _ _ C B A R1 R2 Close) as [SF S].
 exact (l2l_hardswish_transport _ _ _ SF R3 S).
Qed.
Definition l2ac35_pool (y:nat->Z) bias a := l2_max_fold_word 3 (fun l=>l2ac35_lane (y l) bias a).
Definition l2ac35_out y bias a := l2g_mish_word (l2ac35_pool y bias a).
Theorem l2ac35_original : forall (y:nat->Z) bias a (X E:nat->R) D,
 policy_finite bias -> policy_finite a ->
 (forall l,(l<4)%nat -> policy_finite (y l) /\
  Rabs (fp32_word_real (y l)+fp32_word_real bias)<=policy_overflow /\
  Rabs (fp32_word_real (policy_add (y l) bias)-fp32_word_real a)<=policy_overflow /\
  l2l_hardswish_room (l2ac_shift (y l) bias a) /\ Rabs (fp32_word_real (y l)-X l)<=E l /\
  l2ac35_bound (y l) bias a (E l)<=D) ->
 Rabs (fp32_word_real (l2ac35_pool y bias a))<=80 ->
 policy_finite (l2ac35_out y bias a) /\
 Rabs (fp32_word_real (l2ac35_out y bias a)-policy_mish (policy_max_fold 3
  (fun l=>l2l_hardswish (X l+fp32_word_real bias-fp32_word_real a))))<=
 8/5*D+l2a_mish_own (l2ac35_pool y bias a).
Proof.
 intros y bias a X E D B A Each Room.
 assert (Lane:forall l,(l<=3)%nat -> policy_finite (l2ac35_lane (y l) bias a) /\
  Rabs (fp32_word_real (l2ac35_lane (y l) bias a)-l2l_hardswish (X l+fp32_word_real bias-fp32_word_real a))<=D).
 { intros l L;destruct (Each l ltac:(lia)) as [Y [R1 [R2 [R3 [Close Bound]]]]].
   destruct (l2ac35_lane_error _ _ _ _ _ Y B A R1 R2 R3 Close) as [F V];split;[exact F|lra]. }
 destruct (l2_max_fold_word_real 3 (fun l=>l2ac35_lane (y l) bias a)
  ltac:(intros l L;exact (proj1 (Lane l L)))) as [PF PV].
 apply l2a_mish_error;[exact PF|exact Room|].
 unfold l2ac35_pool;rewrite PV;apply policy_transport_max_fold;intros l L;exact (proj2 (Lane l L)).
Qed.

Definition l2ac46_lane c bias a d := policy_subtract (l2_tanh_word (l2ac_shift c bias a)) d.
Definition l2ac46_bound c bias a d E := l2ac_shift_bound c bias a E+
 l2_tanh_own (fp32_word_real (l2ac_shift c bias a))+
 fp32_u*Rabs (fp32_word_real (l2_tanh_word (l2ac_shift c bias a))-fp32_word_real d).
Theorem l2ac46_lane_error : forall c bias a d X E,
 policy_finite c -> policy_finite bias -> policy_finite a -> policy_finite d ->
 Rabs (fp32_word_real c+fp32_word_real bias)<=policy_overflow ->
 Rabs (fp32_word_real (policy_add c bias)-fp32_word_real a)<=policy_overflow ->
 Rabs (fp32_word_real (l2ac_shift c bias a))<=bpow radix2 60 ->
 Rabs (fp32_word_real (l2_tanh_word (l2ac_shift c bias a))-fp32_word_real d)<=policy_overflow ->
 Rabs (fp32_word_real c-X)<=E -> policy_finite (l2ac46_lane c bias a d) /\
 Rabs (fp32_word_real (l2ac46_lane c bias a d)-(tanh (X+fp32_word_real bias-fp32_word_real a)-fp32_word_real d))<=
 l2ac46_bound c bias a d E.
Proof.
 intros c bias a d X E C B A D R1 R2 R3 R4 Close.
 destruct (l2ac_shift_error _ _ _ _ _ C B A R1 R2 Close) as [SF S].
 destruct (l2a_tanh_error _ _ _ SF R3 S) as [TF T].
 exact (l2_transport_subtract_word _ d _ _ TF D R4 T).
Qed.
Definition l2ac_four : Z := 1082130432.
Lemma l2ac_four_value : policy_finite l2ac_four /\ fp32_word_real l2ac_four=4.
Proof.
 split;[split;[unfold floating_raw_valid,l2ac_four;cbn;lia|apply expa_constant_finite;unfold l2ac_four;lia]|].
 unfold l2ac_four;fp32_constant_value 8388608 2097152.
Qed.
Definition l2ac46_sum y bias a d := policy_fold (fun l acc=>policy_add acc (l2ac46_lane (y l) bias a d)) 0%Z 4.
Definition l2ac46_out y bias a d := policy_divide (l2ac46_sum y bias a d) l2ac_four.
Definition l2ac46_exact (X:nat->R) bias a d :=
 policy_sum 4 (fun l=>tanh (X l+fp32_word_real bias-fp32_word_real a)-fp32_word_real d)/4.
Definition l2ac46_total_bound y bias a d (X:nat->R) D :=
 (((1+fp32_u)^4-1)*policy_sum 4 (fun l=>Rabs (tanh (X l+fp32_word_real bias-fp32_word_real a)-fp32_word_real d))+
 4*(1+fp32_u)^4*D)/4+fp32_u*Rabs (fp32_word_real (l2ac46_sum y bias a d)/4)+policy_tiny.
Theorem l2ac46_original : forall (y:nat->Z) bias a d (X E:nat->R) D,
 policy_finite bias -> policy_finite a -> policy_finite d -> 0<=D ->
 (forall l,(l<4)%nat -> policy_finite (y l) /\
  Rabs (fp32_word_real (y l)+fp32_word_real bias)<=policy_overflow /\
  Rabs (fp32_word_real (policy_add (y l) bias)-fp32_word_real a)<=policy_overflow /\
  Rabs (fp32_word_real (l2ac_shift (y l) bias a))<=bpow radix2 60 /\
  Rabs (fp32_word_real (l2_tanh_word (l2ac_shift (y l) bias a))-fp32_word_real d)<=policy_overflow /\
  Rabs (fp32_word_real (y l)-X l)<=E l /\ l2ac46_bound (y l) bias a d (E l)<=D) ->
 (1+fp32_u)^4*policy_sum 4 (fun l=>Rabs (tanh (X l+fp32_word_real bias-fp32_word_real a)-fp32_word_real d))+
 5*(1+fp32_u)^4*D<=policy_overflow ->
 Rabs (fp32_word_real (l2ac46_sum y bias a d)/4)<=policy_overflow ->
 policy_finite (l2ac46_out y bias a d) /\
 Rabs (fp32_word_real (l2ac46_out y bias a d)-l2ac46_exact X bias a d)<=l2ac46_total_bound y bias a d X D.
Proof.
 intros y bias a d X E D B A Df D0 Each Room Divide.
 assert (Lane:forall l,(l<4)%nat -> policy_finite (l2ac46_lane (y l) bias a d) /\
  Rabs (fp32_word_real (l2ac46_lane (y l) bias a d)-(tanh (X l+fp32_word_real bias-fp32_word_real a)-fp32_word_real d))<=D).
 { intros l L;destruct (Each l L) as [Y [R1 [R2 [R3 [R4 [Close Bound]]]]]].
   destruct (l2ac46_lane_error _ _ _ _ _ _ Y B A Df R1 R2 R3 R4 Close) as [F V];split;[exact F|lra]. }
 destruct (policy_transport_sum _ _ D 4 D0 (fun l L=>proj1 (Lane l L))
  (fun l L=>proj2 (Lane l L)) ltac:(replace (INR 4) with 4 by (cbn;lra);replace (4+1) with 5 by ring;exact Room)) as [SF S].
 replace (INR 4) with 4 in S by (cbn;lra).
 destruct l2ac_four_value as [FF FV].
 destruct (policy_transport_divide _ l2ac_four _ _ SF FF ltac:(rewrite FV;lra) ltac:(rewrite FV;exact Divide) S) as [OF O].
 rewrite FV,(Rabs_pos_eq 4) in O by lra.
 split;[exact OF|exact O].
Qed.
