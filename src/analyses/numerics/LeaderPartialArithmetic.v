(** Actual FP32 partial joins from zero retain the exact product-leaf count. *)
From Stdlib Require Import Lists.List Sorting.Permutation ZArith.ZArith Reals.Reals Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding FloatingOps FloatingCompute ExecutionOutcome FloatingNumericalBudget.
From Kcert.Spec.numerics Require Import HalfDotScalar HalfDotGuards FloatingUnits FloatingArithmetic.
From Kcert.Spec.problem Require Import NumericalProfiles.
From Kcert.Analyses Require Import base.RoundedReductionTree halfdot.HalfDotFoldExecution halfdot.HalfDotNumericalTrace.
From Kcert.Analyses.numerics Require Import FloatingReductionHeadroom.
From Kcert.Analyses Require Import halfdot.FP32LocalTrace.
From Kcert.Analyses.numerics Require Import FP32LocalArithmetic.
From Kcert.Analyses.numerics Require Import FP32LocalGuards ActualHalfProductPartitionNumerics.
From Kcert.Analyses.numerics Require Import PreciseFP32Headroom.
Import ListNotations.
Open Scope Z_scope.

Definition leader_reduction_witness iw(terms:list Z)result :=
 match terms with
 |[]=>float_binding_product_units result=Some 0
 |_::_=>seeded_fp32_reduction_trace iw terms(Nat.pred(length terms))result end.
Inductive leader_partial_fold iw : runtime_binding->list runtime_binding->runtime_binding->Prop :=
| LeaderPartialEnd : forall initial,leader_partial_fold iw initial[]initial
| LeaderPartialStep : forall initial partial next rest result,
 eval_floating iw(FloatBinary Binary32 NearestEven ComputeAdd)[initial;partial]=Returned next ->
 leader_partial_fold iw next rest result ->leader_partial_fold iw initial(partial::rest)result.

Theorem local_witness_to_leader_witness : forall iw terms result,
 local_fp32_reduction_witness iw terms result ->leader_reduction_witness iw terms result.
Proof.
 intros iw terms result[Empty|Tree].
 - destruct Empty as[-> ->];vm_compute;reflexivity.
 - destruct terms as[|term rest];[|exact Tree].
   destruct(actual_seeded_fp32_tree_numerical_trace _ _ _ _ Tree)as[units[Units Numerical]].
   pose proof(rounded_tree_leaf_and_join_count _ _ _ _ _ Numerical)as Length;discriminate.
Qed.

Theorem leader_actual_join_witness : forall iw left_terms right_terms left right result total norm,
 leader_reduction_witness iw left_terms left ->leader_reduction_witness iw right_terms right ->
 (length(left_terms++right_terms)<=total)%nat ->reduction_terms_norm(left_terms++right_terms)<=norm ->
 dot_trace_guardb Binary32 DotFP32 total norm=true ->
 eval_floating iw(FloatBinary Binary32 NearestEven ComputeAdd)[left;right]=Returned result ->
 leader_reduction_witness iw(left_terms++right_terms)result.
Proof.
 intros iw left_terms right_terms left right result total norm Left Right Count Norm Guard Add.
 destruct left_terms as[|a before],right_terms as[|b after];cbn[app leader_reduction_witness]in *.
 - exact(actual_fp32_zero_add_units iw left right result 0 Left Right Add).
 - eapply SeededFP32ZeroLeft;eassumption.
 - rewrite app_nil_r; eapply SeededFP32ZeroRight;eassumption.
 - replace(Nat.pred(length(a::before++b::after)))with(S(Nat.pred(length(a::before))+Nat.pred(length(b::after))))%nat
   by(cbn;rewrite length_app;cbn;lia).
   eapply actual_seeded_fp32_tree_guarded_join_precise with(left_terms:=a::before)(right_terms:=b::after)
   (left_count:=Nat.pred(length(a::before)))(right_count:=Nat.pred(length(b::after)))
   (left:=left)(right:=right)(total:=total)(norm:=norm);try eassumption.
   cbn[length]in *;rewrite length_app in Count;cbn[length]in Count;lia.
Qed.

Theorem leader_actual_partial_fold_witness : forall iw prefix chunks partials initial result total norm,
 Forall2(leader_reduction_witness iw)chunks partials ->
 leader_partial_fold iw initial partials result ->leader_reduction_witness iw prefix initial ->
 (length(prefix++concat chunks)<=total)%nat ->reduction_terms_norm(prefix++concat chunks)<=norm ->
 dot_trace_guardb Binary32 DotFP32 total norm=true ->
 leader_reduction_witness iw(prefix++concat chunks)result.
Proof.
 intros iw prefix chunks partials initial result total norm Witnesses;revert prefix initial result;
 induction Witnesses;intros prefix initial result Trace Initial Count Norm Guard.
 - inversion Trace;subst;rewrite app_nil_r;exact Initial.
 - inversion Trace as[|? ? next ? ? Add Following];subst.
   assert(Joined:leader_reduction_witness iw(prefix++x)next).
   { eapply leader_actual_join_witness with(left_terms:=prefix)(right_terms:=x)(left:=initial)(right:=y)(total:=total)(norm:=norm);try eassumption.
     - cbn[concat]in Count;repeat rewrite length_app in Count;repeat rewrite length_app;lia.
     - cbn[concat]in Norm;repeat rewrite reduction_terms_norm_append in Norm;repeat rewrite reduction_terms_norm_append.
       pose proof(reduction_terms_norm_nonnegative(concat l));lia. }
   cbn[concat];rewrite app_assoc;cbn[concat]in Count,Norm.
   eapply IHWitnesses;try eassumption;rewrite <-app_assoc;assumption.
Qed.

Theorem leader_actual_zero_fold_witness : forall iw chunks partials result total norm,
 Forall2(local_fp32_reduction_witness iw)chunks partials ->
 leader_partial_fold iw local_fp32_zero partials result ->
 (length(concat chunks)<=total)%nat ->reduction_terms_norm(concat chunks)<=norm ->
 dot_trace_guardb Binary32 DotFP32 total norm=true ->leader_reduction_witness iw(concat chunks)result.
Proof.
 intros iw chunks partials result total norm Witnesses Trace Count Norm Guard.
 assert(Converted:Forall2(leader_reduction_witness iw)chunks partials).
 { clear Trace Count Norm Guard;induction Witnesses;[constructor|].
   constructor;[apply local_witness_to_leader_witness;exact H|exact IHWitnesses]. }
 change(concat chunks)with([]++concat chunks).
 eapply leader_actual_partial_fold_witness;try eassumption;vm_compute;reflexivity.
Qed.

Theorem leader_actual_nonempty_join_count : forall iw original chunks partials result,
 Permutation original(concat chunks) ->original<>[] ->
 Forall2(local_fp32_reduction_witness iw)chunks partials ->leader_partial_fold iw local_fp32_zero partials result ->
 dot_trace_guardb Binary32 DotFP32(length original)(reduction_terms_norm original)=true ->
 seeded_fp32_reduction_trace iw(concat chunks)(Nat.pred(length original))result.
Proof.
 intros iw original chunks partials result Order Nonempty Witnesses Trace Guard.
 pose proof(Permutation_length Order)as Length.
 destruct(reduction_terms_permutation _ _ Order)as[Sum Norm].
 pose proof(leader_actual_zero_fold_witness iw chunks partials result(length original)(reduction_terms_norm original)
 Witnesses Trace ltac:(lia)ltac:(lia)Guard)as Result.
 destruct(concat chunks)as[|term rest]eqn:Terms.
 - apply Permutation_sym in Order;apply Permutation_nil in Order;contradiction.
 - unfold leader_reduction_witness in Result;rewrite Length;exact Result.
Qed.

Theorem leader_actual_stored_output_relation : forall iw tail initial samples accumulator original source_terms chunks partials result candidate,
 half_dot_fold_trace iw tail initial samples accumulator ->half_dot_terms half_binding_units samples=Some source_terms ->
 float_binding_product_units initial=Some 0 ->source_terms<>[] ->
 dot_trace_guardb Binary32 DotFP32(length samples)(half_dot_term_norm source_terms)=true ->
 dot_trace_guardb Binary16 DotFP32(length samples)(half_dot_term_norm source_terms)=true ->
 eval_floating iw(FloatTruncate NearestEven)[accumulator]=Returned original ->
 Permutation source_terms(concat chunks) ->Forall2(local_fp32_reduction_witness iw)chunks partials ->
 leader_partial_fold iw local_fp32_zero partials result ->
 dot_trace_guardb Binary32 DotFP32(length source_terms)(reduction_terms_norm source_terms)=true ->
 dot_trace_guardb Binary16 DotFP32(length source_terms)(reduction_terms_norm source_terms)=true ->
 eval_floating iw(FloatTruncate NearestEven)[result]=Returned candidate ->
 exists reference actual,original=FloatingBinding(FloatBits Binary16 reference) /\candidate=FloatingBinding(FloatBits Binary16 actual) /\
 floating_budget_equiv Binary16(dot_output_budget DotFP16(length samples)(half_dot_term_norm source_terms))reference actual.
Proof.
 intros iw tail initial samples accumulator original source_terms chunks partials result candidate Source Terms Initial Nonempty SourceGuard SourceOut
 Original Order Witnesses Trace Guard Out Candidate.
 pose proof(leader_actual_nonempty_join_count _ _ _ _ _ Order Nonempty Witnesses Trace Guard)as Tree.
 pose proof(Permutation_length Order)as Count.
 destruct(reduction_terms_permutation _ _ Order)as[Sum Norm].
 assert(Head:reference_below_overflow Binary16 NearestEven(numerical_binding_real result)=true).
 { eapply actual_seeded_fp32_tree_enclosing_output_headroom_precise with(total:=length source_terms)(norm:=reduction_terms_norm source_terms);
   [exact Tree|lia|lia|exact Out]. }
 eapply actual_seeded_fp32_tree_stored_output_relation; eassumption.
Qed.
