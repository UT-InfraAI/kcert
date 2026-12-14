From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics RuntimeBinding RuntimeStructured ExecutionOutcome FloatingOps FloatingCompute FloatingConversions.
From Kcert.Spec.numerics Require Import HalfDotScalar HalfDotRuntimeGuards.
From Kcert.Analyses.numerics Require Import GuardedHalfDotFold.
From Kcert.Spec.numerics Require Import FloatingUnits.
From Kcert.Analyses Require Import halfdot.HalfDotNumericalTrace halfdot.HalfDotFmaExecution.
From Kcert.Analyses Require Import halfdot.FP32LocalSyntax.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Analyses Require Import halfdot.FP32LocalTrace.

From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Lemma local_fp32_step_true_product {product_cap:half_product_cap} : forall iw initial valid lhs rhs product next next_valid,
 (local_fp32_step_trace (product_cap:=product_cap)) iw initial valid lhs rhs product next next_valid ->next_valid=true ->
 valid=true /\exists a b,half_binding_units lhs=Some a /\half_binding_units rhs=Some b /\
 float_binding_product_units product=Some(a*b) /\Z.abs(a*b)<=(bounded_product_units product_cap).
Proof.
 intros iw initial valid lhs rhs product next next_valid
 (el&er&args&lower&upper&joined&L&R&Pair&P&Low&High&Join&Finish&Add) Final.
 apply guarded_dot_and_invert in Join,Finish;rewrite Final in Finish;symmetry in Finish.
 apply Bool.andb_true_iff in Finish as[Valid Joined];rewrite Joined in Join;symmetry in Join.
 apply Bool.andb_true_iff in Join as[Lower Upper];subst valid lower upper;split;[reflexivity|].
 destruct Pair as[-> | ->].
 - eapply (bounded_eval_half_product_guard_runtime (product_cap:=product_cap));eassumption.
 - destruct((bounded_eval_half_product_guard_runtime (product_cap:=product_cap)) _ _ _ _ _ _ R L P Low High)as[b[a[B[A[Product Bound]]]]].
   exists a,b;rewrite Z.mul_comm;auto.
Qed.

Theorem local_fp32_fold_true_products {product_cap:half_product_cap} : forall iw initial valid samples result result_valid,
 (local_fp32_fold_trace (product_cap:=product_cap)) iw initial valid samples result result_valid ->result_valid=true ->
 valid=true /\exists terms,half_dot_terms half_binding_units(local_fp32_operand_samples samples)=Some terms /\
 Forall(fun term=>Z.abs term<=(bounded_product_units product_cap))terms /\
 Forall2(fun product term=>float_binding_product_units product=Some term)(local_fp32_products samples)terms.
Proof.
 intros iw initial valid samples result result_valid Trace;induction Trace;intros Final.
 - split;[exact Final|exists [];repeat split;constructor].
 - destruct(IHTrace Final)as[Next[terms[Terms[Bounds Products]]]].
   destruct((local_fp32_step_true_product (product_cap:=product_cap)) _ _ _ _ _ _ _ _ H Next)as[Valid[a[b[A[B[Product Bound]]]]]].
   split;[exact Valid|exists(a*b::terms);repeat split].
   + cbn[local_fp32_operand_samples map fst snd half_dot_terms] in *;rewrite A,B;fold(local_fp32_operand_samples rest);rewrite Terms;reflexivity.
   + constructor;assumption.
   + cbn[local_fp32_products];constructor;assumption.
Qed.
