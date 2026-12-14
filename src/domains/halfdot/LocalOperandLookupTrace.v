(** Each actual local iteration retains the operand pair obtained from the
    immutable source lookup. This trace preserves the original loop indices. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics RuntimeBinding RuntimeStructured ExecutionOutcome.
From Kcert.Analyses.numerics Require Import GuardedHalfDotFold.
From Kcert.Analyses Require Import halfdot.FP32LocalSyntax halfdot.FP32LocalTrace halfdot.ActualHalfProductPartition.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Section CapacityProductCap.
Context {product_cap:half_product_cap}.
Local Notation local_fp32_fold_trace := (local_fp32_fold_trace (product_cap:=product_cap)).
Local Notation local_fp32_step_trace := (local_fp32_step_trace (product_cap:=product_cap)).
Theorem run_runtime_for_source_operand_trace:forall fuel iw body iv upper step initial valid memory values final source,
 0<=iv->0<=step->
 (forall index seed flag returned next,
 0<=index<upper->body index[seed;guarded_dot_flag_binding flag]memory=Returned(returned,next)->
 next=memory/\exists lhs rhs product result next_flag,
 returned=[result;guarded_dot_flag_binding next_flag]/\
 local_fp32_step_trace iw seed flag lhs rhs product result next_flag/\
 (lhs,rhs)=source(Z.to_nat index))->
 run_runtime_for fuel iw local_fp32_types body iv upper step[initial;guarded_dot_flag_binding valid]memory=Returned(values,final)->
 exists samples result flag,values=[result;guarded_dot_flag_binding flag]/\final=memory/\
 local_fp32_fold_trace iw initial valid samples result flag/\local_fp32_sample_indices iv step samples/\
 (length samples<=fuel)%nat/\Forall(fun sample=>fst sample<upper)samples/\
 upper<=iv+Z.of_nat(length samples)*step/\source_half_operand_identity source samples.
Proof.
 induction fuel as[|fuel IH];intros iw body iv upper step initial valid memory values final source Nonnegative Stride Body Execute;
 unfold run_runtime_for in Execute;cbn[run_typed_for]in Execute;destruct(iv<?upper)eqn:Active.
 - discriminate.
 - inversion Execute;exists [],initial,valid;split;[reflexivity|];split;[reflexivity|];split;[constructor|];split;[constructor|].
   split;[cbn;lia|];split;[constructor|];split;[apply Z.ltb_ge in Active;cbn;lia|constructor].
 - destruct(signed_index_rangeb iw(iv+step));[|discriminate].
   destruct(check_typed_region_result(runtime_arguments_check iw local_fp32_types)
   (body iv[initial;guarded_dot_flag_binding valid]memory))as[[carried state]|reason| |reason|reason]eqn:Iteration;
   cbn[bind_execution]in Execute;try discriminate.
   pose proof(local_fp32_checked_result _ _ _ _ Iteration)as ReturnedBody.
   apply Z.ltb_lt in Active.
   destruct(Body iv initial valid carried state ltac:(lia)ReturnedBody)as[State[lhs[rhs[product[next[next_valid[Carried[Trace Identity]]]]]]]];subst state carried.
   destruct(IH iw body (iv+step) upper step next next_valid memory values final source ltac:(lia)Stride Body Execute)
   as(samples&result&flag&Values&Memory&Following&Indices&Length&Bounds&Stop&Lookup).
   exists((iv,(lhs,(rhs,product)))::samples),result,flag.
   split;[exact Values|];split;[exact Memory|];split;[econstructor;eassumption|].
   split;[constructor;exact Indices|];split;[cbn[length];lia|].
   split;[constructor;[cbn;exact Active|exact Bounds]|].
   split;[cbn[length];rewrite Nat2Z.inj_succ;cbn in Stop;nia|].
   constructor;[exact Identity|exact Lookup].
 - inversion Execute;exists [],initial,valid;split;[reflexivity|];split;[reflexivity|];split;[constructor|];split;[constructor|].
   split;[cbn;lia|];split;[constructor|];split;[apply Z.ltb_ge in Active;cbn;lia|constructor].
Qed.

End CapacityProductCap.
