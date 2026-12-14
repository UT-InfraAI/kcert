(** The false branch reruns the complete original ordered fold from +0. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import RuntimeBinding FloatingOps FloatingCompute ExecutionOutcome.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotExecution halfdot.HalfDotFoldExecution.
From Kcert.Analyses Require Import halfdot.FP32LocalTrace.
From Kcert.Analyses.numerics Require Import FP32LocalGuards ActualHalfProductPartitionNumerics.
Import ListNotations.
Lemma half_dot_pair_fixed_values_deterministic : forall ids first second lhs rhs args actual,
 first<>second ->half_dot_binding_pair ids first second lhs rhs args ->half_dot_binding_pair ids first second lhs rhs actual ->args=actual.
Proof.
 intros ids first second lhs rhs args actual Distinct[[Order Args]|[Order Args]][[Other Actual]|[Other Actual]];
 subst;try reflexivity;inversion Other;congruence.
Qed.
Theorem original_half_dot_step_deterministic : forall iw tail lhs rhs initial first second,
 half_dot_left_extended tail<>half_dot_right_extended tail ->half_dot_carry tail<>half_dot_product tail ->
 half_dot_scalar_trace iw tail lhs rhs initial first ->half_dot_scalar_trace iw tail lhs rhs initial second ->first=second.
Proof.
 intros iw tail lhs rhs initial first second Extended Carry
 (el&er&product&multiply&add&L&R&Pair&Product&AddPair&Add)
 (al&ar&actual_product&actual_multiply&actual_add&AL&AR&APair&AProduct&AAddPair&AAdd).
 rewrite L in AL;inversion AL;subst al;rewrite R in AR;inversion AR;subst ar.
 pose proof(half_dot_pair_fixed_values_deterministic _ _ _ _ _ _ _ Extended Pair APair)as ->.
 rewrite Product in AProduct;inversion AProduct;subst actual_product.
 pose proof(half_dot_pair_fixed_values_deterministic _ _ _ _ _ _ _ Carry AddPair AAddPair)as ->.
 rewrite Add in AAdd;inversion AAdd;reflexivity.
Qed.
Theorem original_half_dot_complete_fold_deterministic : forall iw tail initial samples first second,
 half_dot_left_extended tail<>half_dot_right_extended tail ->half_dot_carry tail<>half_dot_product tail ->
 half_dot_fold_trace iw tail initial samples first ->half_dot_fold_trace iw tail initial samples second ->first=second.
Proof.
 intros iw tail initial samples first second Extended Carry Trace;revert second;
 induction Trace;intros second Actual.
 - inversion Actual;reflexivity.
 - inversion Actual as[|? ? ? ? actual_next ? ? Step Following];subst.
   pose proof(original_half_dot_step_deterministic _ _ _ _ _ _ _ Extended Carry H Step)as ->.
   apply IHTrace;exact Following.
Qed.
Theorem leader_complete_original_zero_fallback_exact : forall iw tail samples original_result fallback_result original candidate,
 half_dot_left_extended tail<>half_dot_right_extended tail ->half_dot_carry tail<>half_dot_product tail ->
 half_dot_fold_trace iw tail local_fp32_zero samples original_result ->
 half_dot_fold_trace iw tail local_fp32_zero samples fallback_result ->
 eval_floating iw(FloatTruncate NearestEven)[original_result]=Returned original ->
 eval_floating iw(FloatTruncate NearestEven)[fallback_result]=Returned candidate ->candidate=original.
Proof.
 intros iw tail samples original_result fallback_result original candidate Extended Carry Source Fallback Original Candidate.
 pose proof(original_half_dot_complete_fold_deterministic _ _ _ _ _ _ Extended Carry Source Fallback)as ->.
 rewrite Original in Candidate;inversion Candidate;reflexivity.
Qed.
