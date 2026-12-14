(** Execute a static FP32 reduction plan and retain its complete leaf sequence. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding FloatingOps FloatingCompute ExecutionOutcome.
From Kcert.Analyses Require Import base.BalancedReductionPlan halfdot.OriginalOperandReconstruction.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.
Fixpoint reduction_plan_terms(chunks:list(list Z))plan:list Z:=match plan with
 |ReductionLeaf index=>nth index chunks[]
 |ReductionJoin lhs rhs=>reduction_plan_terms chunks lhs++reduction_plan_terms chunks rhs end.
Fixpoint eval_partial_reduction_plan iw partials plan:execution_outcome runtime_binding:=match plan with
 |ReductionLeaf index=>match nth_error partials index with Some partial=>Returned partial|None=>Unsupported "missing reduction partial" end
 |ReductionJoin lhs rhs=>bind_execution(eval_partial_reduction_plan iw partials lhs)(fun a=>
 bind_execution(eval_partial_reduction_plan iw partials rhs)(fun b=>
 eval_floating iw(FloatBinary Binary32 NearestEven ComputeAdd)[a;b]))end.
Lemma reduction_plan_terms_leaves:forall plan chunks,
 reduction_plan_terms chunks plan=List.concat(map(fun index=>nth index chunks[])(reduction_plan_leaves plan)).
Proof.
 induction plan;intros chunks;cbn[reduction_plan_terms reduction_plan_leaves map List.concat].
 - rewrite app_nil_r;reflexivity.
 - rewrite map_app,concat_app,IHplan1,IHplan2;reflexivity.
Qed.
Theorem balanced_reduction_plan_terms:forall lanes plan chunks,
 balanced_reduction_plan lanes=Some plan->List.length chunks=lanes->reduction_plan_terms chunks plan=List.concat chunks.
Proof.
 intros lanes plan chunks Plan Length;rewrite reduction_plan_terms_leaves,(balanced_reduction_plan_covers _ _ Plan),<-Length,source_indexed_values_complete;reflexivity.
Qed.
Theorem partial_reduction_plan_zero:forall plan iw partials result,
 (forall index value,nth_error partials index=Some value->value=FloatingBinding(FloatBits Binary32 0))->
 eval_partial_reduction_plan iw partials plan=Returned result->result=FloatingBinding(FloatBits Binary32 0).
Proof.
 induction plan as[index|lhs IHlhs rhs IHrhs];intros iw partials result Zero Run;cbn[eval_partial_reduction_plan]in Run.
 - destruct(nth_error partials index)as[value|]eqn:Lookup;[|discriminate].
   injection Run as Equal;subst result;apply(Zero _ _ Lookup).
 - destruct(eval_partial_reduction_plan iw partials lhs)as[a|reason| |reason|reason]eqn:Left;cbn[bind_execution]in Run;try discriminate.
   destruct(eval_partial_reduction_plan iw partials rhs)as[b|reason| |reason|reason]eqn:Right;cbn[bind_execution]in Run;try discriminate.
   rewrite(IHlhs _ _ _ Zero Left),(IHrhs _ _ _ Zero Right)in Run.
   destruct iw;vm_compute in Run;injection Run;auto.
Qed.
