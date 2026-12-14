(** Transport the shifted-channel computation through the phase contraction
    budget, the lane-local maximum and the shared XOR denominator. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lra Lia.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingHardware.
From Kcert.Spec.target Require Import HardwareArithmetic.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding FloatingHardwareBound FloatingSubtraction
  PolicyActivations PolicyOperations PolicySelection PolicySoftmax PolicySoftmaxWords.
From Kcert.Analyses.numerics Require Import WgmmaVolumeWord.
From Kcert.Policies.kernelbench_l2_49 Require Import CompactChannel CompactMaximum CompactArithmetic
  CompactPolicy CompactReductionBounds.
Local Open Scope R_scope.

Definition l49_logit_row (phase bias:nat->Z) channel := policy_add (phase channel) (bias channel).
Definition l49_exact_row d h w batch weights input (bias:nat->Z) channel :=
  wp3_exact 32 64 d h w batch channel weights input+fp32_word_real (bias channel).

Theorem l49_compact_channel_from_phase_words : forall hw combine d h w batch weights input phase bias terms
    softmax sigmoid_exp output cap low high floor delta lane channel,
  fp32_hardware_documented hw -> l49_finite_max_combine combine ->
  (lane<32)%nat -> (channel<64)%nat -> 0<=delta ->
  (forall c, (c<64)%nat ->
    wp3_phase_word 32 64 d h w batch c false weights input (phase c) /\
    policy_finite (bias c) /\ Rabs (fp32_word_real (phase c)+fp32_word_real (bias c)) <= policy_overflow /\
    wp3_error 32 64 d h w batch c false weights input+
      fp32_u*Rabs (fp32_word_real (phase c)+fp32_word_real (bias c)) <= delta) ->
  let logits:=l49_logit_row phase bias in
  (forall a b, (a<64)%nat -> (b<64)%nat -> fp32_word_real (logits a)-fp32_word_real (logits b)<=64) ->
  let maximum:=l49_xor_value combine (l49_pair combine logits) 5 lane in
  0<=low -> 0<=high -> 0<=floor -> 0<=l49_sum_gamma<1 -> low+INR 64*floor<1 ->
  (forall j, policy_finite (terms j) /\ 0<=fp32_word_real (terms j)<=cap) ->
  (forall j, (j<64)%nat -> let e:=exp (fp32_word_real (logits j)-fp32_word_real maximum) in
    (1-low)*e-floor<=fp32_word_real (terms j)<=(1+high)*e) ->
  l49_tree_room cap ->
  let denominator:=l49_xor_value policy_add (l49_pair policy_add terms) 5 lane in
  bpow radix2 (-126)<=Rabs (fp32_word_real denominator)<bpow radix2 126 ->
  Rabs (fp32_word_real (terms channel)/fp32_word_real denominator)<bpow radix2 128*(2097151/2097152) ->
  floating_hardware_binary_compute hw HardwareFP32DivV1 (terms channel) denominator=Some softmax ->
  Rabs (fp32_word_real softmax)<=policy_overflow ->
  floating_hardware_compute hw HardwareFP32ExpV1 (floating_compute_flip_sign Binary32 softmax)=Some sigmoid_exp ->
  exp (-fp32_word_real softmax)*(1+fp32_exp_hw_rho (-fp32_word_real softmax))<bpow radix2 128 ->
  Rabs (1+fp32_word_real sigmoid_exp)<=policy_overflow ->
  let sigden:=fp32_word_real (l49_div_denominator sigmoid_exp) in
  bpow radix2 (-126)<=sigden<bpow radix2 126 ->
  Rabs (1/sigden)<bpow radix2 128*(2097151/2097152) ->
  hardware_rcp hw (l49_div_denominator sigmoid_exp)=output ->
  policy_finite output /\
  Rabs (fp32_word_real output - policy_sigmoid (policy_softmax 64 (l49_exact_row d h w batch weights input bias) channel)) <=
    l49_sigmoid_own softmax sigmoid_exp +
    (l49_softmax_word_budget logits terms denominator low high floor channel +
    (exp (2*delta)-1)*policy_softmax 64 (policy_row_values logits) channel)/4.
Proof.
  intros hw combine d h w batch weights input phase bias terms softmax sigmoid_exp output cap low high floor delta lane channel
    Doc Combine Lane Channel Delta Words logits Spread maximum Low High Floor Gamma Positive TermFinite TermBounds Room
    denominator DenRange Quotient Q SoftRange SigExp ExpRange AddRange sigden SigRange SigQuot Out.
  assert (Logits:forall c, (c<64)%nat -> policy_finite (logits c) /\
    Rabs (fp32_word_real (logits c)-l49_exact_row d h w batch weights input bias c)<=delta).
  { intros c C. unfold logits,l49_logit_row,l49_exact_row.
    eapply l49_phase_logit_error; eassumption. }
  assert (Max : policy_row_max 64 logits maximum 64).
  { unfold maximum. apply l49_xor_channel_maximum_by; try assumption.
    intros c C. exact (proj1 (Logits c C)). }
  assert (Denom : denominator=l49_sum_word terms) by (unfold denominator;now apply l49_xor_sum).
  rewrite Denom in DenRange,Quotient,Q |- *.
  exact (l49_finish_budget hw logits terms maximum softmax sigmoid_exp output cap low high floor
    (l49_exact_row d h w batch weights input bias) delta channel Doc Channel Delta (fun c C=>proj2 (Logits c C))
    Max Low High Floor Gamma Positive TermFinite TermBounds Room DenRange Quotient Q SoftRange SigExp ExpRange AddRange
    SigRange SigQuot Out).
Qed.

(** The admitted shift and exponential instructions establish the leaf
    bounds used by the XOR denominator proof. Each term uses the maximum
    from its owning lane, which may preserve a different zero sign. *)
Theorem l49_ordered_channel_terms : forall hw logits terms radius rho cap lane,
  fp32_hardware_documented hw -> (lane<32)%nat ->
  (forall channel,(channel<64)%nat -> policy_finite (logits channel)) ->
  (forall i j,(i<64)%nat -> (j<64)%nat -> fp32_word_real (logits i)-fp32_word_real (logits j)<=radius) ->
  radius<=policy_overflow -> 0<=rho<1 ->
  0<=1+l49_exp_high rho radius<=cap ->
  l49_exp_floor<=(1-rho)*exp (-radius-fp32_u*radius) ->
  let maximum:=l49_xor_value policy_max_step (l49_pair policy_max_step logits) 5 lane in
  (forall j,(j<64)%nat ->
    let owned_maximum:=l49_xor_value policy_max_step (l49_pair policy_max_step logits) 5 (j mod 32) in
    let shifted:=policy_subtract (logits j) owned_maximum in
    let v:=fp32_word_real shifted in
    fp32_exp_hw_rho v<=rho /\ exp v*(1+fp32_exp_hw_rho v)<bpow radix2 128 /\
    floating_hardware_compute hw HardwareFP32ExpV1 shifted=Some (terms j)) ->
  forall j,(j<64)%nat ->
    policy_finite (terms j) /\ 0<=fp32_word_real (terms j)<=cap /\
    let ideal:=exp (fp32_word_real (logits j)-fp32_word_real maximum) in
    (1-l49_exp_low rho radius)*ideal-l49_exp_floor<=fp32_word_real (terms j)<=(1+l49_exp_high rho radius)*ideal.
Proof.
  intros hw logits terms radius rho cap lane Doc Lane Finite Spread Room Rho Cap Floor maximum Exp j J.
  set (owned_lane:=(j mod 32)%nat).
  set (owned_maximum:=l49_xor_value policy_max_step (l49_pair policy_max_step logits) 5 owned_lane).
  assert (Owner:(owned_lane<32)%nat) by (apply Nat.mod_upper_bound;lia).
  destruct (l49_xor_channel_maximum logits radius lane Lane Finite Spread) as [_ [[a [A At]] Outer]].
  destruct (l49_xor_channel_maximum logits radius owned_lane Owner Finite Spread) as [Max [[b [B Bt]] Range]].
  fold maximum in At,Outer. fold owned_maximum in Max,Bt,Range.
  assert (Same:fp32_word_real owned_maximum=fp32_word_real maximum).
  { destruct (Range a A) as [_ [Low _]]. destruct (Outer b B) as [_ [High _]]. lra. }
  destruct (Range j J) as [Word [OwnedOrder Radius]].
  destruct (Exp j J) as [Local [Available Instruction]].
  destruct (l49_shifted_hardware_term hw (logits j) owned_maximum (terms j) radius rho Doc Word Max
    ltac:(lra) Room Rho Local Available Floor Instruction) as [Produced [Nonnegative Between]].
  rewrite Same in Between,OwnedOrder.
  split;[exact Produced|]. split;[split;[exact Nonnegative|]|exact Between].
  eapply Rle_trans;[exact (proj2 Between)|].
  assert (Unit:exp (fp32_word_real (logits j)-fp32_word_real maximum)<=1).
  { rewrite <-exp_0. apply policy_exp_monotone. lra. }
  eapply Rle_trans;[|exact (proj2 Cap)].
  replace (1+l49_exp_high rho radius) with ((1+l49_exp_high rho radius)*1) at 2 by ring.
  apply Rmult_le_compat_l; [exact (proj1 Cap)|exact Unit].
Qed.
