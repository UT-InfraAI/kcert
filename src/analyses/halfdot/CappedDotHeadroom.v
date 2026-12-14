(** Compiler-derived headroom from the existing finite product cap and count. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingValue AccumulationBudget.
From Kcert.Spec.problem Require Import NumericalProfiles.
From Kcert.Spec.numerics Require Import HalfDotGuards.
From Kcert.Analyses Require Import base.RoundedReductionTree.
Import ListNotations.
Open Scope Z_scope.
Lemma accumulation_budget_norm_monotone : forall steps denominator noise first second,
  0<denominator -> first<=second ->
  accumulation_error_budget steps denominator noise first<=
  accumulation_error_budget steps denominator noise second.
Proof.
  induction steps;intros;cbn [accumulation_error_budget];[lia|].
  specialize (IHsteps denominator noise first second H H0).
  pose proof (budget_ceil_mono
    (first+accumulation_error_budget steps denominator noise first)
    (second+accumulation_error_budget steps denominator noise second) denominator ltac:(lia) H);lia.
Qed.
Lemma dot_budget_norm_monotone : forall profile steps first second,
 first<=second -> dot_accumulation_budget profile steps first<=dot_accumulation_budget profile steps second.
Proof.
 intros;unfold dot_accumulation_budget;apply accumulation_budget_norm_monotone;
 [destruct profile;cbn;lia|assumption].
Qed.
Lemma capped_terms_norm_bound : forall terms cap,
 Forall (fun term=>Z.abs term<=cap) terms ->
 reduction_terms_norm terms<=Z.of_nat (length terms)*cap.
Proof.
 intros terms cap Bounds;induction Bounds;cbn [reduction_terms_norm length];[lia|].
 rewrite Nat2Z.inj_succ;lia.
Qed.
Definition capped_dot_product_units : Z :=128*2^48.
Definition capped_dot_maximum_norm : Z :=256*capped_dot_product_units.
Lemma capped_dot_four_maximum_guards :
 dot_trace_guardb Binary32 DotFP32 256 capped_dot_maximum_norm=true /\
 dot_trace_guardb Binary16 DotFP32 256 capped_dot_maximum_norm=true /\
 dot_trace_guardb Binary32 DotFP16 256 capped_dot_maximum_norm=true /\
 dot_trace_guardb Binary16 DotFP16 256 capped_dot_maximum_norm=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem dot_trace_guard_downward : forall format profile count maximum norm bound,
 (count<=maximum)%nat -> 0<=norm -> norm<=bound ->
 dot_trace_guardb format profile maximum bound=true ->
 dot_trace_guardb format profile count norm=true.
Proof.
 intros format profile count maximum norm bound Count Norm Bound Guard.
 unfold dot_trace_guardb in *;apply andb_true_iff in Guard as [Nonnegative Limit].
 apply Z.leb_le in Limit;apply andb_true_iff;split;apply Z.leb_le;[assumption|].
 pose proof (dot_budget_norm_monotone profile count norm bound Bound).
 pose proof (dot_accumulation_budget_count_monotone profile bound count maximum ltac:(lia) Count);lia.
Qed.
Theorem capped_dot_terms_headroom : forall terms format `{Harith : floating_arithmetic_format format} profile,
 (length terms<=256)%nat ->
 Forall (fun term=>Z.abs term<=capped_dot_product_units) terms ->
 dot_trace_guardb format profile (length terms) (reduction_terms_norm terms)=true.
Proof.
 intros terms format Harith profile Count Caps.
 assert (Bound:reduction_terms_norm terms<=capped_dot_maximum_norm).
 { pose proof (capped_terms_norm_bound _ _ Caps).
   unfold capped_dot_maximum_norm.
   assert (Z.of_nat (length terms)<=256) by (apply Nat2Z.inj_le in Count;exact Count).
   assert (0<=capped_dot_product_units) by (change (0<=36028797018963968);lia).
   nia. }
 eapply dot_trace_guard_downward;[exact Count|apply reduction_terms_norm_nonnegative|exact Bound|].
 destruct capped_dot_four_maximum_guards as [G32 [G16 [H32 H16]]];destruct format;try discriminate Harith;destruct profile;assumption.
Qed.
