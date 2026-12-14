(** #38. The trace starts from the eight cropped physical planes. The
    numerical endpoint is the scaled softmax at the logical destination. *)
From Stdlib Require Import ZArith Reals Lia.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding PolicyOperations PolicySoftmax PolicySoftmaxWords.
From Kcert.Analyses.numerics Require Import WgmmaVolumeWord PhaseTailLayout PhaseTailFold PhaseTailPermutation.
From Kcert.Policies.kernelbench_l2_softmax_tf32 Require Import SpatialPolicy.
Open Scope R_scope.

Definition pt38_logit cb word := l2ts38_v (fun _=>word) cb 0%nat.
Definition pt38_exp cb word := policy_shifted_exp (pt38_logit cb word) policy_one.

Theorem pt38_certified_softmax : forall live size offset row read lanes steps partials total
  ic oc d h w b o wt xp X E ext cb D i scale,
  let n:=pt_volume (pt_double live) in let slots:=(8*lanes)%nat in
  let y:=pt_gather live size offset row read in let v:=l2ts38_v y cb in
  let ideal:=fun p=>wp3_model_sum ic oc (d p) (h p) (w p) b o (fun i j=>fp32_word_real (wt i)*X j) in
  let carry:=fun p=>wp3_model_sum ic oc (d p) (h p) (w p) b o (fun i j=>Rabs (fp32_word_real (wt i))*E j) in
  let logits:=fun p=>Rmin (Rmax (ideal p+fp32_word_real cb) 0) 1 in
  let prob:=policy_divide (pt38_exp cb (y i)) total in
  pt_volume live=(steps*lanes)%nat ->
  pt_check 8 lanes steps (fun p u=>pt38_exp cb (pt_load live size offset row read p u)) partials total=true ->
  (3<=n)%nat -> (slots+steps<=1024)%nat -> INR n<=262144 -> (i<n)%nat -> 0<=D ->
  (forall j,Rabs (fp32_word_real (xp j)-X j)<=E j) -> policy_finite cb ->
  (forall p,(p<n)%nat -> wp3_phase_word ic oc (d p) (h p) (w p) b o (ext p) wt xp (y p) /\
    Rabs (fp32_word_real (y p)+fp32_word_real cb)<=policy_overflow /\
    wp3_error ic oc (d p) (h p) (w p) b o (ext p) wt xp + carry p +
      fp32_u*Rabs (fp32_word_real (y p)+fp32_word_real cb)<=D) ->
  policy_finite scale -> Rabs (fp32_word_real prob*fp32_word_real scale)<=policy_overflow ->
  policy_finite (policy_multiply prob scale) /\
  Rabs (fp32_word_real (policy_multiply prob scale)-policy_softmax n logits i*fp32_word_real scale)<=
  Rabs (fp32_word_real scale)*l2ts_bounded_carry 1 n slots steps v D i+
    fp32_u*Rabs (fp32_word_real prob*fp32_word_real scale)+policy_tiny.
Proof.
  intros live size offset row read lanes steps partials total ic oc d h w b o wt xp X E ext cb D i scale
    n slots y v ideal carry logits prob Shape Check N Depth Capacity I D0 Pool Bias Each Scale Room.
  destruct (pt_check_sound _ _ _ _ _ _ Check) as [_ Total].
  rewrite (pt_gather_packet _ _ _ _ _ _ _ _ Shape) in Total.
  set (order:=pt_order live lanes). set (idx:=pt_inverse live lanes i).
  assert (Count:n=(slots*steps)%nat) by (unfold n,slots; rewrite pt_double_volume,Shape;ring).
  destruct (pt_inverse_site _ _ _ _ Shape I) as [Index Back]. fold idx order slots in Index,Back.
  assert (Reindexed: l2ts_packet_word (fun j=>v (order j)) policy_one n slots steps idx=prob).
  { unfold l2ts_packet_word,prob. rewrite Back,Total. reflexivity. }
  pose proof (l2ts38_wgmma_original ic oc (fun j=>d (order j)) (fun j=>h (order j)) (fun j=>w (order j))
    b o wt xp X E (fun j=>ext (order j)) n slots steps (fun j=>y (order j)) cb D idx scale
    N Count Depth Capacity ltac:(lia) D0 Pool Bias) as Bound.
  specialize (Bound (fun p P=>Each (order p) (pt_order_bound live lanes steps p Shape P)) Scale).
  rewrite <-Reindexed in Room. specialize (Bound Room).
  change (policy_finite (policy_multiply (l2ts_packet_word (fun j=>v (order j)) policy_one n slots steps idx) scale) /\
    Rabs (fp32_word_real (policy_multiply (l2ts_packet_word (fun j=>v (order j)) policy_one n slots steps idx) scale)-
      policy_softmax n (fun j=>logits (order j)) idx*fp32_word_real scale)<=
    Rabs (fp32_word_real scale)*l2ts_bounded_carry 1 n slots steps (fun j=>v (order j)) D idx+
    fp32_u*Rabs (fp32_word_real (l2ts_packet_word (fun j=>v (order j)) policy_one n slots steps idx)*fp32_word_real scale)+
    policy_tiny) in Bound.
  rewrite Reindexed in Bound. unfold l2ts_bounded_carry in Bound |- *.
  pose proof (pt_order_softmax live lanes steps logits idx Shape) as Ref.
  pose proof (pt_order_softmax live lanes steps (fun j=>fp32_word_real (v j)) idx Shape) as Words.
  fold n order in Ref,Words. rewrite Ref,Words,Back in Bound. exact Bound.
Qed.
