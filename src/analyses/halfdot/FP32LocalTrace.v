(** Actual product and guard traces. No finite-value restriction is imposed on the caller. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics RuntimeBinding RuntimeStructured ExecutionOutcome FloatingOps FloatingCompute FloatingConversions.
From Kcert.Spec.numerics Require Import HalfDotScalar HalfDotRuntimeGuards.
From Kcert.Analyses.numerics Require Import GuardedHalfDotFold.
From Kcert.Spec.numerics Require Import FloatingUnits.
From Kcert.Analyses Require Import halfdot.HalfDotNumericalTrace halfdot.HalfDotFmaExecution.
From Kcert.Analyses Require Import halfdot.FP32LocalSyntax.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Section CapacityProductCap.
Context {product_cap:half_product_cap}.
Local Notation half_product_guard_negative_bits := (bounded_product_negative_bits product_cap).
Local Notation half_product_guard_positive_bits := (bounded_product_positive_bits product_cap).
Definition local_fp32_zero := FloatingBinding(FloatBits Binary32 0).
Definition local_fp32_step_trace iw initial valid lhs rhs product next next_valid :=
 exists el er args lower upper joined,
 eval_floating iw FloatExtend[lhs]=Returned el /\
 eval_floating iw FloatExtend[rhs]=Returned er /\half_dot_value_pair args el er /\
 eval_floating iw(FloatBinary Binary32 NearestEven ComputeMultiply)args=Returned product /\
 eval_floating iw(FloatCompare Binary32 FloatOrderedLessEqual)
 [FloatingBinding(FloatBits Binary32 half_product_guard_negative_bits);product]=Returned(guarded_dot_flag_binding lower) /\
 eval_floating iw(FloatCompare Binary32 FloatOrderedLessEqual)
 [product;FloatingBinding(FloatBits Binary32 half_product_guard_positive_bits)]=Returned(guarded_dot_flag_binding upper) /\
 eval_scalar iw guarded_dot_and_operation[guarded_dot_flag_value lower;guarded_dot_flag_value upper]=Returned(guarded_dot_flag_value joined) /\
 eval_scalar iw guarded_dot_and_operation[guarded_dot_flag_value valid;guarded_dot_flag_value joined]=Returned(guarded_dot_flag_value next_valid) /\
 eval_floating iw(FloatBinary Binary32 NearestEven ComputeAdd)[initial;product]=Returned next.
Lemma local_fp32_step_false : forall iw initial lhs rhs product next next_valid,
 local_fp32_step_trace iw initial false lhs rhs product next next_valid ->next_valid=false.
Proof.
 intros iw initial lhs rhs product next next_valid(el&er&args&lower&upper&joined&L&R&Pair&P&Low&High&Join&Finish&Add).
 apply guarded_dot_and_invert in Finish;cbn in Finish;exact Finish.
Qed.
Definition local_fp32_samples := list(Z*(runtime_binding*(runtime_binding*runtime_binding))).
Definition local_fp32_operand_samples(samples:local_fp32_samples) := map(fun sample=>(fst sample,(fst(snd sample),fst(snd(snd sample)))))samples.
Definition local_fp32_products(samples:local_fp32_samples) := map(fun sample=>snd(snd(snd sample)))samples.
Inductive local_fp32_fold_trace iw : runtime_binding->bool->local_fp32_samples->runtime_binding->bool->Prop :=
| LocalFP32End : forall initial valid,local_fp32_fold_trace iw initial valid [] initial valid
| LocalFP32Step : forall initial valid index lhs rhs product next next_valid rest result result_valid,
 local_fp32_step_trace iw initial valid lhs rhs product next next_valid ->
 local_fp32_fold_trace iw next next_valid rest result result_valid ->
 local_fp32_fold_trace iw initial valid((index,(lhs,(rhs,product)))::rest)result result_valid.
Theorem local_fp32_fold_false_persistent : forall iw initial valid samples result result_valid,
 local_fp32_fold_trace iw initial valid samples result result_valid ->valid=false ->result_valid=false.
Proof.
 intros iw initial valid samples result result_valid Trace;induction Trace;intros False;[exact False|].
 apply IHTrace;subst valid;eapply local_fp32_step_false;exact H.
Qed.
Lemma local_fp32_checked_result : forall iw outcome values memory,
 check_runtime_region_result iw local_fp32_types outcome=Returned(values,memory)->outcome=Returned(values,memory).
Proof.
 intros iw outcome values memory Checked;destruct outcome as[[bindings state]|reason| |reason|reason];
 unfold check_runtime_region_result,check_typed_region_result in Checked;cbn[bind_execution]in Checked;try discriminate.
 destruct(runtime_arguments_check iw local_fp32_types bindings);[|discriminate].
 inversion Checked;reflexivity.
Qed.
Inductive local_fp32_sample_indices : Z->Z->local_fp32_samples->Prop :=
| LocalFP32IndicesEnd : forall start stride,local_fp32_sample_indices start stride []
| LocalFP32IndicesStep : forall start stride lhs rhs product rest,
 local_fp32_sample_indices(start+stride)stride rest ->
 local_fp32_sample_indices start stride((start,(lhs,(rhs,product)))::rest).
Theorem run_runtime_for_local_fp32_trace : forall fuel iw body iv upper step initial valid memory values final,
 (forall index seed flag state returned next,
 body index[seed;guarded_dot_flag_binding flag]state=Returned(returned,next)->
 next=state /\exists lhs rhs product result next_flag,returned=[result;guarded_dot_flag_binding next_flag] /\
 local_fp32_step_trace iw seed flag lhs rhs product result next_flag)->
 run_runtime_for fuel iw local_fp32_types body iv upper step[initial;guarded_dot_flag_binding valid]memory=Returned(values,final)->
 exists samples result flag,values=[result;guarded_dot_flag_binding flag] /\final=memory /\
 local_fp32_fold_trace iw initial valid samples result flag /\local_fp32_sample_indices iv step samples /\
 (length samples<=fuel)%nat /\Forall(fun sample=>fst sample<upper)samples /\
 upper<=iv+Z.of_nat(length samples)*step.
Proof.
 induction fuel as[|fuel IH];intros iw body iv upper step initial valid memory values final Body Execute;
 unfold run_runtime_for in Execute;cbn[run_typed_for]in Execute;destruct(iv<?upper)eqn:Active.
 - discriminate.
 - inversion Execute;exists [],initial,valid;repeat split;try reflexivity;try constructor;
   apply Z.ltb_ge in Active;cbn;lia.
 - destruct(signed_index_rangeb iw(iv+step));[|discriminate].
   destruct(check_typed_region_result(runtime_arguments_check iw local_fp32_types)
   (body iv[initial;guarded_dot_flag_binding valid]memory))as[[carried state]|reason| |reason|reason]eqn:Iteration;
   cbn[bind_execution]in Execute;try discriminate.
   pose proof(local_fp32_checked_result _ _ _ _ Iteration)as ReturnedBody.
   destruct(Body _ _ _ _ _ _ ReturnedBody)as[State[lhs[rhs[product[next[next_valid[Carried Trace]]]]]]];subst state carried.
   destruct(IH _ _ _ _ _ _ _ _ _ _ Body Execute)as(samples&result&flag&Values&Memory&Following&Indices&Length&Bounds&Stop).
   exists((iv,(lhs,(rhs,product)))::samples),result,flag.
   split;[exact Values|];split;[exact Memory|];split;[econstructor;eassumption|].
   split;[constructor;exact Indices|];split;[cbn[length];lia|].
   split;[constructor;[cbn;apply Z.ltb_lt;exact Active|exact Bounds]|].
   cbn[length];rewrite Nat2Z.inj_succ;cbn in Stop;nia.
 - inversion Execute;exists [],initial,valid;repeat split;try reflexivity;try constructor;
   apply Z.ltb_ge in Active;cbn;lia.
Qed.

Theorem local_fp32_empty_lane : forall fuel iw body lane upper stride memory,
 upper<=lane ->run_runtime_for fuel iw local_fp32_types body lane upper stride
 [local_fp32_zero;guarded_dot_flag_binding true]memory=Returned([local_fp32_zero;guarded_dot_flag_binding true],memory).
Proof.
 intros;unfold run_runtime_for;destruct fuel;cbn[run_typed_for];
 rewrite(proj2(Z.ltb_ge _ _)H);reflexivity.
Qed.

End CapacityProductCap.
