(** End-to-end word bounds for L2 #49/#91 and the reusable pieces for #38.
    The TF32 stage supplies [l2t_related]; the device premise enters there.
    Every later operation is a strict word operation of the registered source.
    Source-to-word links are checked independently at every original output. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingExpInput FloatingApproxRounding
 PolicySums PolicyOperations PolicyChains PolicyTransport PolicyActivations PolicySoftmax PolicySoftmaxWords.
From Kcert.Spec.machine Require Import Tf32PhaseConvContraction.
From Kcert.Analyses.numerics Require Import Tf32PhaseConvExact WgmmaVolumeWord.
From Kcert.Policies.kernelbench_l2_conv_epilogue Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_8 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_65 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_tconv Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_softmax Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_softmax_conv Require Import ChainPolicy.
Open Scope R_scope.

Definition l2ts_v (y cb:nat->Z) : nat->Z := fun c=>policy_add (y c) (cb c).
Definition l2ts_x s w x b p (cb:nat->Z) : nat->R :=
 fun c=>tq_exact s w x b c p+fp32_word_real (cb c).
Definition l2ts_envelope s w x b p (y cb:nat->Z) c : R :=
 l2t_E0 s w x b c p+fp32_u*Rabs (fp32_word_real (y c)+fp32_word_real (cb c)).

Theorem l2ts_logits_close : forall n s w x b p (y cb:nat->Z) D,
 l2t_words s w x ->
 (forall c,(c<n)%nat -> l2t_related s w x b c p (y c) /\ policy_finite (cb c) /\
  Rabs (fp32_word_real (y c)+fp32_word_real (cb c))<=policy_overflow /\
  l2ts_envelope s w x b p y cb c<=D) ->
 forall c,(c<n)%nat -> policy_finite (l2ts_v y cb c) /\
 Rabs (fp32_word_real (l2ts_v y cb c)-l2ts_x s w x b p cb c)<=D.
Proof.
 intros n s w x b p y cb D Words Each c C.
 destruct (Each c C) as [Related [CB [Room Upper]]].
 destruct (l2t_conv s w x b c p (y c) Words Related) as [YF Y].
 destruct (policy_transport_add_word _ (cb c) _ _ YF CB Room Y) as [VF VE].
 split;[exact VF|unfold l2ts_v,l2ts_x,l2ts_envelope in *;lra].
Qed.

Corollary l2ts_side128 : l2s_side 128 1 128 64.
Proof.
 apply l2s_side_original;[apply Nat.ltb_lt|idtac|apply Nat.leb_le|apply Nat.leb_le];vm_compute;reflexivity.
Qed.

Definition l2ts49_out (y cb:nat->Z) m c : Z := l2_sigmoid_word (l2c_softmax_word (l2ts_v y cb) m 64 c).
Definition l2ts49_exact s w x b p cb c : R := policy_sigmoid (policy_softmax 64 (l2ts_x s w x b p cb) c).
Definition l2ts49_bound (y cb:nat->Z) (m:Z) D c : R := l2c_carry 64 64 (l2ts_v y cb) D c/4+l2_sigmoid_own.

Theorem l2ts49_original : forall s w x b p (y cb:nat->Z) m D c,
 (c<64)%nat -> 0<=D -> l2t_words s w x ->
 (forall cc,(cc<64)%nat -> l2t_related s w x b cc p (y cc) /\ policy_finite (cb cc) /\
  Rabs (fp32_word_real (y cc)+fp32_word_real (cb cc))<=policy_overflow /\
  l2ts_envelope s w x b p y cb cc<=D) ->
 policy_row_max 64 (l2ts_v y cb) m 64 ->
 Rabs (fp32_word_real (l2c_softmax_word (l2ts_v y cb) m 64 c))<=policy_overflow ->
 policy_finite (l2ts49_out y cb m c) /\
 Rabs (fp32_word_real (l2ts49_out y cb m c)-l2ts49_exact s w x b p cb c)<=l2ts49_bound y cb m D c.
Proof.
 intros s w x b p y cb m D c C D0 Words Each Row Room.
 destruct (l2c_softmax_error 64 (l2ts_v y cb) m 64 (l2ts_x s w x b p cb) D c
  l2c_side64 Row C D0) as [SF S].
 { intros cc CC;exact (proj2 (l2ts_logits_close 64 s w x b p y cb D Words Each cc CC)). }
 exact (l2_sigmoid_transport _ _ _ SF Room S).
Qed.

(** All 64 channels at this position are read from the same spatial phase.
    The phase-word bound carries the rounding and contraction error to the
    original transposed sum before bias, channel softmax and sigmoid. *)
Theorem l2ts49_wgmma_original : forall ic d h w b wt x (y cb:nat->Z) m D c,
 let logits:=fun cc=>wp3_exact ic 64 d h w b cc wt x+fp32_word_real (cb cc) in
 (c<64)%nat -> 0<=D ->
 (forall cc,(cc<64)%nat -> wp3_phase_word ic 64 d h w b cc false wt x (y cc) /\
  policy_finite (cb cc) /\
  Rabs (fp32_word_real (y cc)+fp32_word_real (cb cc))<=policy_overflow /\
  wp3_error ic 64 d h w b cc false wt x+
    fp32_u*Rabs (fp32_word_real (y cc)+fp32_word_real (cb cc))<=D) ->
 policy_row_max 64 (l2ts_v y cb) m 64 ->
 Rabs (fp32_word_real (l2c_softmax_word (l2ts_v y cb) m 64 c))<=policy_overflow ->
 policy_finite (l2ts49_out y cb m c) /\
 Rabs (fp32_word_real (l2ts49_out y cb m c)-policy_sigmoid (policy_softmax 64 logits c))<=
 l2ts49_bound y cb m D c.
Proof.
 intros ic d h w b wt x y cb m D c logits C D0 Each Row Room.
 destruct (l2c_softmax_error 64 (l2ts_v y cb) m 64 logits D c l2c_side64 Row C D0) as [SF S].
 { intros cc CC;destruct (Each cc CC) as (Stage & CB & Head & Upper).
   destruct (wp3_phase_word_bound _ _ _ _ _ _ _ _ _ _ _ Stage) as [YF Y].
   destruct (policy_transport_add_word _ (cb cc) _ _ YF CB Head Y) as [_ V].
   unfold logits,l2ts_v; eapply Rle_trans; [exact V|exact Upper]. }
 exact (l2_sigmoid_transport _ _ _ SF Room S).
Qed.

Definition l2ts91_softmax (y cb:nat->Z) m c : Z := l2c_softmax_word (l2ts_v y cb) m 128 c.
Definition l2ts91_add y cb m (bias:nat->Z) c : Z := policy_add (l2ts91_softmax y cb m c) (bias c).
Definition l2ts91_scaled y cb m bias c : Z := policy_multiply (l2ts91_add y cb m bias c) l2_two.
Definition l2ts91_out y cb m bias c : Z := l2_sigmoid_word (l2ts91_scaled y cb m bias c).
Definition l2ts91_exact s w x b p cb (bias:nat->Z) c : R :=
 policy_sigmoid ((policy_softmax 128 (l2ts_x s w x b p cb) c+fp32_word_real (bias c))*2).
Definition l2ts91_bound (y cb:nat->Z) m (bias:nat->Z) D c : R :=
 (2*(l2c_carry 128 64 (l2ts_v y cb) D c+
     fp32_u*Rabs (fp32_word_real (l2ts91_softmax y cb m c)+fp32_word_real (bias c)))+
  fp32_u*Rabs (fp32_word_real (l2ts91_add y cb m bias c)*2)+policy_tiny)/4+l2_sigmoid_own.

Theorem l2ts91_original : forall s w x b p (y cb bias:nat->Z) m D c,
 (c<128)%nat -> 0<=D -> l2t_words s w x ->
 (forall cc,(cc<128)%nat -> l2t_related s w x b cc p (y cc) /\ policy_finite (cb cc) /\
  Rabs (fp32_word_real (y cc)+fp32_word_real (cb cc))<=policy_overflow /\
  l2ts_envelope s w x b p y cb cc<=D) ->
 policy_row_max 128 (l2ts_v y cb) m 64 -> policy_finite (bias c) ->
 Rabs (fp32_word_real (l2ts91_softmax y cb m c)+fp32_word_real (bias c))<=policy_overflow ->
 Rabs (fp32_word_real (l2ts91_add y cb m bias c)*2)<=policy_overflow ->
 Rabs (fp32_word_real (l2ts91_scaled y cb m bias c))<=policy_overflow ->
 policy_finite (l2ts91_out y cb m bias c) /\
 Rabs (fp32_word_real (l2ts91_out y cb m bias c)-l2ts91_exact s w x b p cb bias c)<=
  l2ts91_bound y cb m bias D c.
Proof.
 intros s w x b p y cb bias m D c C D0 Words Each Row Bias R1 R2 R3.
 destruct (l2c_softmax_error 128 (l2ts_v y cb) m 64 (l2ts_x s w x b p cb) D c
  l2ts_side128 Row C D0) as [SF S].
 { intros cc CC;exact (proj2 (l2ts_logits_close 128 s w x b p y cb D Words Each cc CC)). }
 fold (l2ts91_softmax y cb m c) in SF,S.
 destruct (policy_transport_add_word _ (bias c) _ _ SF Bias R1 S) as [AF A].
 destruct l2_two_value as [Two TV].
 destruct (policy_transport_scale _ l2_two _ _ AF Two ltac:(rewrite TV;exact R2) A) as [TF T].
 rewrite TV,(Rabs_pos_eq 2) in T by lra.
 destruct (l2_sigmoid_transport _ _ _ TF R3 T) as [OF O].
 split;[exact OF|unfold l2ts91_bound,l2ts91_exact,l2ts91_add,l2ts91_scaled in *;exact O].
Qed.
