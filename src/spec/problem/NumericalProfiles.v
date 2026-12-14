(** * Finite dot-product profiles in exact product units (2^-48).
    FP16 products of finite FP16 inputs fit exactly in FP32. A reduction pass
    supplies the local rounding and exceptional-value proofs for its schedule.
    [DotFP32Reassociated] is the FP32-output profile [fp32-reassociated-fma/v1]:
    its norm is in units of 2^-298 and its budget is [reassociated_fma_output_budget]. *)
From Stdlib Require Import ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import FloatingBits AccumulationBudget FloatingNumericalBudget.
Open Scope Z_scope.
Inductive dot_accuracy_profile := DotFP32 | DotFP16 | DotFP32Reassociated | DotFP16Reassociated.
Definition dot_rounding_denominator profile :=
  match profile with DotFP32 | DotFP32Reassociated | DotFP16Reassociated=>16777216 | DotFP16=>2048 end.
Definition dot_rounding_noise profile :=
  match profile with DotFP32 | DotFP32Reassociated | DotFP16Reassociated=>0 | DotFP16=>8388608 end.
Definition dot_accumulation_budget profile count norm :=
  accumulation_error_budget count (dot_rounding_denominator profile)
    (dot_rounding_noise profile) norm.
Definition dot_stored_budget profile count norm :=
  final_rounding_budget 2048 8388608 norm (dot_accumulation_budget profile count norm).
Definition dot_output_budget profile count norm :=
  match count with O=>0 | S _=>
    budget_ceil (dot_stored_budget DotFP32 count norm+dot_stored_budget profile count norm) 16777216
  end.
Lemma dot_stored_budget_nonnegative : forall profile count norm,
  0<=norm -> 0<=dot_stored_budget profile count norm.
Proof.
  intros;unfold dot_stored_budget,final_rounding_budget.
  assert (He:0<=dot_accumulation_budget profile count norm).
  { apply accumulation_error_nonnegative;destruct profile;cbn;lia. }
  pose proof (budget_ceil_nonnegative (norm+dot_accumulation_budget profile count norm) 2048 ltac:(lia) ltac:(lia));lia.
Qed.
Theorem dot_output_budget_nonnegative : forall profile count norm,
  0<=norm -> 0<=dot_output_budget profile count norm.
Proof.
  intros profile [|count] norm H;cbn [dot_output_budget];[lia|].
  apply budget_ceil_nonnegative;[pose proof (dot_stored_budget_nonnegative DotFP32 (S count) norm H);
    pose proof (dot_stored_budget_nonnegative profile (S count) norm H);lia|lia].
Qed.
Theorem finite_dot_result_budget : forall profile count norm ideal reference actual x y,
  (0<count)%nat -> 0<=norm ->
  floating_raw_valid Binary16 reference -> floating_raw_valid Binary16 actual ->
  floating_finite_units Binary16 reference=Some x ->
  floating_finite_units Binary16 actual=Some y ->
  Z.abs(16777216*x-ideal)<=dot_stored_budget DotFP32 count norm ->
  Z.abs(16777216*y-ideal)<=dot_stored_budget profile count norm ->
  floating_budget_equiv Binary16 (dot_output_budget profile count norm) reference actual.
Proof.
  intros profile count norm ideal reference actual x y Hcount Hnorm Hr Ha Ex Ey Hx Hy.
  split;[apply dot_output_budget_nonnegative;exact Hnorm|].
  split;[exact Hr|]. split;[exact Ha|]. right;exists x,y.
  split;[exact Ex|]. split;[exact Ey|].
  destruct count;[lia|];cbn [dot_output_budget]. eapply finite_outputs_budget;[lia|exact Hx|exact Hy].
Qed.

(** * [fp32-reassociated-fma/v1]: an FP32 output reassociated from a serial FMA chain.
    The source stores the FP32 result of [count] single-rounding FMA steps from +0.
    [norm] is the sum of |a*b| over the step operands in units of 2^-298.
    A candidate may evaluate the same exact terms in any rounded binary tree.
    Every rounding of either order satisfies the FP32 nearest-even envelope
    (relative 2^-24, absolute 2^148 in these units). The serial order has at
    most [count] roundings and every tree at most [2*count-1]. The budget is
    in units of 2^-149 between the two stored FP32 words. *)
Definition reassociated_fma_step_budget steps norm :=
  accumulation_error_budget steps 16777216 (2^148) norm.
Definition reassociated_fma_output_budget count norm :=
  match count with O=>0 | S _=>
    budget_ceil (reassociated_fma_step_budget count norm+reassociated_fma_step_budget (2*count-1) norm) (2^149)
  end.
Theorem reassociated_fma_output_budget_nonnegative : forall count norm,
  0<=norm -> 0<=reassociated_fma_output_budget count norm.
Proof.
  intros [|count] norm H;cbn [reassociated_fma_output_budget];[lia|].
  unfold reassociated_fma_step_budget.
  pose proof (accumulation_error_nonnegative (S count) 16777216 (2^148) norm ltac:(lia) ltac:(lia) H).
  pose proof (accumulation_error_nonnegative (2*S count-1) 16777216 (2^148) norm ltac:(lia) ltac:(lia) H).
  apply budget_ceil_nonnegative;lia.
Qed.
(** * [fp16-reassociated-fma/v1]: an FP16 output truncated from a reassociated FP32 FMA chain.
    The source accumulates [count] single-rounding FP32 FMAs from +0 and truncates to FP16.
    [norm] is the sum of |a*b| over the step operands in units of 2^-298.
    The final nearest-even FP32 -> FP16 truncation adds relative error 2^-11 and subnormal
    noise 2^-25 = 2^273 in units of 2^-298. Converting to FP16 output units of 2^-24
    (= 2^274 units of 2^-298) yields [reassociated_fma_fp16_output_budget]. *)
Definition reassociated_fma_fp16_stored_budget steps norm :=
  final_rounding_budget 2048 (2^273) norm (reassociated_fma_step_budget steps norm).
Definition reassociated_fma_fp16_output_budget count norm :=
  match count with O=>0 | S _=>
    budget_ceil (reassociated_fma_fp16_stored_budget count norm+
                 reassociated_fma_fp16_stored_budget (2*count-1) norm) (2^274)
  end.
Lemma reassociated_fma_fp16_stored_budget_nonnegative : forall steps norm,
  0<=norm -> 0<=reassociated_fma_fp16_stored_budget steps norm.
Proof.
  intros steps norm H;unfold reassociated_fma_fp16_stored_budget,final_rounding_budget,reassociated_fma_step_budget.
  assert (He:0<=accumulation_error_budget steps 16777216 (2^148) norm).
  { apply accumulation_error_nonnegative;lia. }
  pose proof (budget_ceil_nonnegative (norm+accumulation_error_budget steps 16777216 (2^148) norm) 2048 ltac:(lia) ltac:(lia));lia.
Qed.
Theorem reassociated_fma_fp16_output_budget_nonnegative : forall count norm,
  0<=norm -> 0<=reassociated_fma_fp16_output_budget count norm.
Proof.
  intros [|count] norm H;cbn [reassociated_fma_fp16_output_budget];[lia|].
  pose proof (reassociated_fma_fp16_stored_budget_nonnegative (S count) norm H).
  pose proof (reassociated_fma_fp16_stored_budget_nonnegative (2*S count-1) norm H).
  apply budget_ceil_nonnegative;lia.
Qed.
(** The budget a rounded-dot recipe selects for a profile. *)
Definition profile_output_budget profile count norm :=
  match profile with
  | DotFP32Reassociated=>reassociated_fma_output_budget count norm
  | DotFP16Reassociated=>reassociated_fma_fp16_output_budget count norm
  | _=>dot_output_budget profile count norm end.
Theorem profile_output_budget_nonnegative : forall profile count norm,
  0<=norm -> 0<=profile_output_budget profile count norm.
Proof.
  intros [| | |] count norm H;cbn [profile_output_budget];
    [apply dot_output_budget_nonnegative|apply dot_output_budget_nonnegative
    |apply reassociated_fma_output_budget_nonnegative|apply reassociated_fma_fp16_output_budget_nonnegative];exact H.
Qed.
