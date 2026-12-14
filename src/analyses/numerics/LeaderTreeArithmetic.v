(** Actual pairwise joins reuse the existing FP32 headroom and output budget. *)
From Stdlib Require Import Lists.List Strings.String Sorting.Permutation ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding FloatingOps FloatingCompute FloatingNumericalBudget ExecutionOutcome.
From Kcert.Spec.problem Require Import NumericalProfiles.
From Kcert.Analyses Require Import base.RoundedReductionTree halfdot.FP32LocalTrace halfdot.HalfDotFoldExecution halfdot.HalfDotNumericalTrace halfdot.OriginalOperandReconstruction.
From Kcert.Analyses.numerics Require Import FP32LocalArithmetic LeaderPartialArithmetic FloatingReductionHeadroom PreciseFP32Headroom.
From Kcert.Spec.numerics Require Import HalfDotScalar HalfDotGuards FloatingUnits FloatingArithmetic.
From Kcert.Analyses Require Import base.BalancedReductionPlan halfdot.ReductionPlanExecution.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.
Lemma partial_witness_at_index:forall iw chunks partials index partial,
 Forall2(leader_reduction_witness iw)chunks partials->nth_error partials index=Some partial->
 leader_reduction_witness iw(nth index chunks[])partial.
Proof.
 intros iw chunks partials index partial Witnesses;revert index partial;induction Witnesses;intros[|index]partial Found;cbn in Found;try discriminate.
 - injection Found as Equal;subst;exact H.
 - cbn;apply IHWitnesses;exact Found.
Qed.
Theorem actual_partial_reduction_tree_witness:forall plan iw chunks partials result total norm,
 Forall2(leader_reduction_witness iw)chunks partials->
 (List.length(reduction_plan_terms chunks plan)<=total)%nat->reduction_terms_norm(reduction_plan_terms chunks plan)<=norm->
 dot_trace_guardb Binary32 DotFP32 total norm=true->
 eval_partial_reduction_plan iw partials plan=Returned result->
 leader_reduction_witness iw(reduction_plan_terms chunks plan)result.
Proof.
 induction plan as[index|lhs IHlhs rhs IHrhs];intros iw chunks partials result total norm Witnesses Count Norm Guard Run.
 - cbn[eval_partial_reduction_plan]in Run;destruct(nth_error partials index)as[partial|]eqn:Found;[|discriminate].
   injection Run as Equal;subst partial;eapply partial_witness_at_index;eassumption.
 - cbn[eval_partial_reduction_plan]in Run.
   destruct(eval_partial_reduction_plan iw partials lhs)as[a|reason| |reason|reason]eqn:Left;
   cbn[bind_execution]in Run;try discriminate.
   destruct(eval_partial_reduction_plan iw partials rhs)as[b|reason| |reason|reason]eqn:Right;
   cbn[bind_execution]in Run;try discriminate.
   cbn[reduction_plan_terms]in Count,Norm|-*.
   eapply leader_actual_join_witness with(left:=a)(right:=b)(total:=total)(norm:=norm);try eassumption.
   + eapply IHlhs;try eassumption.
     * rewrite length_app in Count;lia.
     * rewrite reduction_terms_norm_append in Norm;pose proof(reduction_terms_norm_nonnegative(reduction_plan_terms chunks rhs));lia.
   + eapply IHrhs;try eassumption.
     * rewrite length_app in Count;lia.
     * rewrite reduction_terms_norm_append in Norm;pose proof(reduction_terms_norm_nonnegative(reduction_plan_terms chunks lhs));lia.
Qed.
Theorem balanced_leader_nonempty_join_count:forall iw lanes plan original chunks partials result,
 balanced_reduction_plan lanes=Some plan->List.length chunks=lanes->
 Permutation original(List.concat chunks)->original<>[]->
 Forall2(local_fp32_reduction_witness iw)chunks partials->
 dot_trace_guardb Binary32 DotFP32(List.length original)(reduction_terms_norm original)=true->
 eval_partial_reduction_plan iw partials plan=Returned result->
 seeded_fp32_reduction_trace iw(List.concat chunks)(Nat.pred(List.length original))result.
Proof.
 intros iw lanes plan original chunks partials result Plan Chunks Order Nonempty Witnesses Guard Run.
 assert(Converted:Forall2(leader_reduction_witness iw)chunks partials).
 { clear Plan Chunks Order Nonempty Guard Run;induction Witnesses;[constructor|].
 constructor;[apply local_witness_to_leader_witness;exact H|exact IHWitnesses]. }
 pose proof(Permutation_length Order)as Count.
 destruct(reduction_terms_permutation _ _ Order)as[Sum Norm].
 assert(Witness:leader_reduction_witness iw(List.concat chunks)result).
 { rewrite<-(balanced_reduction_plan_terms _ _ _ Plan Chunks).
 eapply actual_partial_reduction_tree_witness with(total:=List.length original)(norm:=reduction_terms_norm original);try eassumption;
 rewrite(balanced_reduction_plan_terms _ _ _ Plan Chunks);lia. }
 destruct(List.concat chunks)as[|term rest]eqn:Terms.
 - apply Permutation_sym in Order;apply Permutation_nil in Order;contradiction.
 - cbn[leader_reduction_witness]in Witness;rewrite Count;exact Witness.
Qed.
Theorem balanced_leader_stored_output_relation:forall iw lanes plan tail initial samples accumulator original source_terms chunks partials result candidate,
 half_dot_fold_trace iw tail initial samples accumulator->half_dot_terms half_binding_units samples=Some source_terms->
 float_binding_product_units initial=Some 0->source_terms<>[]->
 dot_trace_guardb Binary32 DotFP32(List.length samples)(half_dot_term_norm source_terms)=true->
 dot_trace_guardb Binary16 DotFP32(List.length samples)(half_dot_term_norm source_terms)=true->
 eval_floating iw(FloatTruncate NearestEven)[accumulator]=Returned original->
 balanced_reduction_plan lanes=Some plan->List.length chunks=lanes->
 Permutation source_terms(List.concat chunks)->Forall2(local_fp32_reduction_witness iw)chunks partials->
 eval_partial_reduction_plan iw partials plan=Returned result->
 dot_trace_guardb Binary32 DotFP32(List.length source_terms)(reduction_terms_norm source_terms)=true->
 dot_trace_guardb Binary16 DotFP32(List.length source_terms)(reduction_terms_norm source_terms)=true->
 eval_floating iw(FloatTruncate NearestEven)[result]=Returned candidate->
 exists reference actual,original=FloatingBinding(FloatBits Binary16 reference)/\candidate=FloatingBinding(FloatBits Binary16 actual)/\
 floating_budget_equiv Binary16(dot_output_budget DotFP16(List.length samples)(half_dot_term_norm source_terms))reference actual.
Proof.
 intros iw lanes plan tail initial samples accumulator original source_terms chunks partials result candidate Source Terms Initial Nonempty SourceGuard SourceOut Original
 Plan Chunks Order Witnesses Run Guard Out Candidate.
 pose proof(balanced_leader_nonempty_join_count iw lanes plan source_terms chunks partials result Plan Chunks Order Nonempty Witnesses Guard Run)as Tree.
 pose proof(Permutation_length Order)as Count;destruct(reduction_terms_permutation _ _ Order)as[Sum Norm].
 assert(Head:reference_below_overflow Binary16 NearestEven(numerical_binding_real result)=true).
 { eapply actual_seeded_fp32_tree_enclosing_output_headroom_precise with(total:=List.length source_terms)(norm:=reduction_terms_norm source_terms);
 [exact Tree|lia|lia|exact Out]. }
 eapply actual_seeded_fp32_tree_stored_output_relation;eassumption.
Qed.
