(** Arithmetic consumes actual guarded products. Enclosing headroom is a compiler obligation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Reals.Reals Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding FloatingOps FloatingCompute ExecutionOutcome FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.numerics Require Import HalfDotScalar HalfDotGuards.
From Kcert.Analyses.numerics Require Import FloatingReductionTree.
From Kcert.Spec.numerics Require Import FloatingUnits FlocqBridge FloatingArithmetic.
From Kcert.Spec.problem Require Import NumericalProfiles.
From Kcert.Analyses Require Import halfdot.HalfDotNumericalTrace base.RoundedReductionTree.
From Kcert.Analyses.numerics Require Import FloatingReductionHeadroom.
From Kcert.Analyses Require Import halfdot.FP32LocalSyntax.
From Kcert.Analyses Require Import halfdot.FP32LocalTrace.
From Kcert.Analyses.numerics Require Import FP32LocalGuards.
From Kcert.Analyses.numerics Require Import PreciseFP32Headroom.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Lemma local_fp32_true_step_leaf {product_cap:half_product_cap} : forall iw initial valid lhs rhs product next next_valid,
 (local_fp32_step_trace (product_cap:=product_cap)) iw initial valid lhs rhs product next next_valid ->next_valid=true ->
 exists a b,half_binding_units lhs=Some a /\half_binding_units rhs=Some b /\
 seeded_fp32_reduction_trace iw[a*b]0 product /\
 eval_floating iw(FloatBinary Binary32 NearestEven ComputeAdd)[initial;product]=Returned next.
Proof.
 intros iw initial valid lhs rhs product next next_valid Trace True.
 destruct((local_fp32_step_true_product (product_cap:=product_cap)) _ _ _ _ _ _ _ _ Trace True)as[_[a[b[A[B[Product Cap]]]]]].
 destruct Trace as(el&er&args&lower&upper&joined&L&R&Pair&P&Low&High&Join&Finish&Add).
 exists a,b;repeat split;try assumption.
 apply SeededFP32Product;destruct Pair as[-> | ->].
 - eapply FP32DotProduct;eassumption.
 - replace(a*b)with(b*a)by ring;eapply FP32DotProduct;eassumption.
Qed.
Definition local_fp32_reduction_witness iw terms result :=
 (terms=[] /\result=local_fp32_zero) \/
 seeded_fp32_reduction_trace iw terms(Nat.pred(length terms))result.
(** The enclosing norm and count discharge every actual local add guard. *)
Theorem local_fp32_fold_enclosing_seeded_transport {product_cap:half_product_cap} : forall iw initial valid samples result final_flag,
 (local_fp32_fold_trace (product_cap:=product_cap)) iw initial valid samples result final_flag ->final_flag=true ->
 forall terms prefix count total norm,
 half_dot_terms half_binding_units(local_fp32_operand_samples samples)=Some terms ->
 (count+length terms<=total)%nat ->reduction_terms_norm(prefix++terms)<=norm ->
 dot_trace_guardb Binary32 DotFP32 total norm=true ->
 seeded_fp32_reduction_trace iw prefix count initial ->
 seeded_fp32_reduction_trace iw(prefix++terms)(count+length terms)result.
Proof.
 intros iw initial valid samples result final_flag Trace;induction Trace;
 intros True terms prefix count total norm Terms Count Norm Guard Seed.
 - cbn[local_fp32_operand_samples half_dot_terms]in Terms;inversion Terms;subst terms.
   rewrite app_nil_r,Nat.add_0_r;exact Seed.
 - destruct((local_fp32_fold_true_products (product_cap:=product_cap)) _ _ _ _ _ _ Trace True)as[NextTrue _].
   destruct((local_fp32_true_step_leaf (product_cap:=product_cap)) _ _ _ _ _ _ _ _ H NextTrue)as[a[b[A[B[Leaf Add]]]]].
   cbn[local_fp32_operand_samples map fst snd half_dot_terms]in Terms;rewrite A,B in Terms.
   fold(local_fp32_operand_samples rest)in Terms.
   destruct(half_dot_terms half_binding_units(local_fp32_operand_samples rest))as[remaining|]eqn:Remaining;[|discriminate].
   inversion Terms;subst terms.
   assert(Joined:seeded_fp32_reduction_trace iw(prefix++[a*b])(S count)next).
   { replace(S count)with(S(count+0))%nat by lia.
     eapply actual_seeded_fp32_tree_guarded_join_precise with(total:=total)(norm:=norm);[exact Seed|exact Leaf| | |exact Guard|exact Add].
     - cbn[length]in Count;lia.
     - rewrite reduction_terms_norm_append in Norm|-*;cbn[reduction_terms_norm]in Norm|-*.
       pose proof(reduction_terms_norm_nonnegative remaining);lia. }
   assert(RemainingCount:(S count+length remaining<=total)%nat)by(cbn[length]in Count;lia).
   assert(RemainingNorm:reduction_terms_norm((prefix++[a*b])++remaining)<=norm).
   { rewrite <-app_assoc;cbn[app];exact Norm. }
   pose proof(IHTrace True remaining(prefix++[a*b])(S count)total norm eq_refl RemainingCount RemainingNorm Guard Joined)as Result.
   rewrite <-app_assoc in Result;cbn[app]in Result.
   replace(count+length((a*b)%Z::remaining))%nat with(S count+length remaining)%nat by(cbn;lia);exact Result.
Qed.
Theorem local_fp32_zero_enclosing_reduction {product_cap:half_product_cap} : forall iw samples result terms total norm,
 (local_fp32_fold_trace (product_cap:=product_cap)) iw local_fp32_zero true samples result true ->
 half_dot_terms half_binding_units(local_fp32_operand_samples samples)=Some terms ->
 (length terms<=total)%nat ->reduction_terms_norm terms<=norm ->
 dot_trace_guardb Binary32 DotFP32 total norm=true ->local_fp32_reduction_witness iw terms result.
Proof.
 intros iw samples result terms total norm Trace Terms Count Norm Guard.
 destruct samples as[|[index[lhs[rhs product]]]rest].
 - cbn[local_fp32_operand_samples half_dot_terms]in Terms;inversion Terms;subst terms;inversion Trace;subst;left;auto.
 - inversion Trace as[|? ? ? ? ? ? next next_valid ? ? ? Step Following];subst.
   destruct((local_fp32_fold_true_products (product_cap:=product_cap)) _ _ _ _ _ _ Following eq_refl)as[NextTrue _].
   destruct((local_fp32_true_step_leaf (product_cap:=product_cap)) _ _ _ _ _ _ _ _ Step NextTrue)as[a[b[A[B[Leaf Add]]]]].
   cbn[local_fp32_operand_samples map fst snd half_dot_terms]in Terms;rewrite A,B in Terms;fold(local_fp32_operand_samples rest)in Terms.
   destruct(half_dot_terms half_binding_units(local_fp32_operand_samples rest))as[remaining|]eqn:Remaining;[|discriminate].
   inversion Terms;subst terms.
   assert(Zero:float_binding_product_units local_fp32_zero=Some 0)by(vm_compute;reflexivity).
   assert(First:seeded_fp32_reduction_trace iw[a*b]0 next)by(eapply SeededFP32ZeroLeft;[exact Zero|exact Leaf|exact Add]).
   pose proof((local_fp32_fold_enclosing_seeded_transport (product_cap:=product_cap)) _ _ _ _ _ _ Following eq_refl remaining[a*b]0 total norm
   Remaining ltac:(cbn[length]in Count;cbn;lia) Norm Guard First)as Result.
   right;cbn[app Nat.add length Nat.pred]in *;exact Result.
Qed.

Theorem local_fp32_nonempty_enclosing_tree {product_cap:half_product_cap} : forall iw samples result terms total norm,
 (local_fp32_fold_trace (product_cap:=product_cap)) iw local_fp32_zero true samples result true ->
 half_dot_terms half_binding_units(local_fp32_operand_samples samples)=Some terms ->samples<>[] ->
 (length terms<=total)%nat ->reduction_terms_norm terms<=norm ->
 dot_trace_guardb Binary32 DotFP32 total norm=true ->
 exists units,float_binding_product_units result=Some units /\
 rounded_reduction_tree 16777216 0 terms(Nat.pred(length terms))units.
Proof.
 intros iw samples result terms total norm Trace Terms Nonempty Count Norm Guard.
 destruct((local_fp32_zero_enclosing_reduction (product_cap:=product_cap)) _ _ _ _ _ _ Trace Terms Count Norm Guard)as[Empty|Seeded].
 - destruct Empty as[Empty _];subst terms.
   pose proof(half_dot_terms_length _ _ _ Terms)as Length;unfold local_fp32_operand_samples in Length;rewrite length_map in Length.
   cbn in Length;destruct samples;[contradiction|discriminate].
 - eapply actual_seeded_fp32_tree_numerical_trace;exact Seeded.
Qed.
