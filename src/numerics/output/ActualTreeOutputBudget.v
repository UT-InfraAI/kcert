(** Actual balanced joins use the existing guarded FP16 output budget. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding FloatingOps FloatingCompute FloatingResult FloatingNumericalBudget ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory Memref.
From Kcert.Spec.problem Require Import NumericalProfiles.
From Kcert.Analyses Require Import halfdot.HalfDotFoldExecution halfdot.HalfDotNumericalTrace halfdot.HalfDotSourceContextTrace halfdot.FP32LocalTrace halfdot.ActualLaneIndices halfdot.ImmutablePartitionCorrespondence halfdot.ActualHalfProductPartition halfdot.LeaderFlags.
From Kcert.Domains.halfdot Require Import PublishedLeaderFold.
From Kcert.Analyses Require Import halfdot.OriginalOperandLookup halfdot.OriginalOperandReconstruction base.BalancedReductionPlan halfdot.ReductionPlanExecution base.RoundedReductionTree halfdot.CappedDotHeadroom halfdot.CapacityDotHeadroom.
From Kcert.Spec.numerics Require Import HalfDotScalar.
From Kcert.Analyses.numerics Require Import ActualLeaderCoupling ActualHalfProductPartitionNumerics LeaderPartialArithmetic FP32LocalGuards.
From Kcert.Numerics.output Require Import PublishedParallelPolicy EmptyPublishedOutput.
From Kcert.Analyses.numerics Require Import LeaderTreeArithmetic.
From Kcert.Spec.numerics Require Import FloatingUnits.
From Kcert.Analyses.numerics Require Import FP32LocalArithmetic.
From Kcert.Spec.numerics Require Import HalfDotGuards.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Theorem actual_tree_output_meets_original_fp16_recipe {product_cap:half_product_cap}:forall iw cfg owner memory partial_view flag_view lanes count plan samples published source_samples
 tail source_result reference ordered_sum flag candidate,
 balanced_reduction_plan lanes=Some plan->
 dense_owned_word_access iw cfg owner memory partial_view(Z.of_nat lanes)->
 dense_owned_word_access iw cfg owner memory flag_view(Z.of_nat lanes)->(0<lanes)%nat->length samples=lanes->capacity_product_guardb product_cap count=true->
 (forall lane,(lane<lanes)%nat->actual_lane_complete_indices lanes count lane(nth lane samples[]))->
 Forall(source_half_operand_identity(original_operand_lookup source_samples))samples->Forall2((actual_local_published_trace (product_cap:=product_cap)) iw)samples published->
 published_leader_fold_trace iw cfg owner memory partial_view flag_view(Z.of_nat lanes)0 local_fp32_zero true published ordered_sum flag->
 immutable_source_operand_samples(original_operand_lookup source_samples)(seq 0 count)=source_samples->length source_samples=count->
 half_dot_fold_trace iw tail local_fp32_zero source_samples source_result->
 eval_floating iw(FloatTruncate NearestEven)[source_result]=Returned(FloatingBinding(FloatBits Binary16 reference))->floating_raw_valid Binary16 reference->
 (if flag then exists result,eval_partial_reduction_plan iw(map fst published)plan=Returned result/\
 eval_floating iw(FloatTruncate NearestEven)[result]=Returned candidate else candidate=FloatingBinding(FloatBits Binary16 reference))->
 exists actual,candidate=FloatingBinding(FloatBits Binary16 actual)/\
 floating_budget_equiv Binary16(actual_flag_error_contribution flag source_samples)reference actual/\
 floating_budget_equiv Binary16(original_guarded_fp16_budget source_samples)reference actual.
Proof.
 intros iw cfg owner memory partial_view flag_view lanes count plan samples published source_samples tail source_result reference ordered_sum flag candidate
 Plan PA FA Positive Length Count Complete Identity Traces Published Reconstructed SourceLength Source Original Valid Selected.
 destruct flag.
 - destruct Selected as[result[Tree Candidate]].
   destruct count as[|count].
   + assert(SourceEmpty:source_samples=[])by(apply length_zero_iff_nil;exact SourceLength).
     subst source_samples;inversion Source;subst source_result.
     pose proof(actual_zero_count_all_lanes_have_no_samples _ _ Length Complete)as Empty.
     pose proof((actual_zero_count_published_values(product_cap:=product_cap)) _ _ _ Empty Traces)as Values.
     assert(Partials:Forall(fun partial=>partial=local_fp32_zero)(map fst published)).
     { apply Forall_map;eapply Forall_impl;[|exact Values];intros[partial valid]Equal;inversion Equal;reflexivity. }
     assert(Zero:result=local_fp32_zero).
     { eapply partial_reduction_plan_zero;[|exact Tree].
       intros index value Found;exact(proj1(Forall_forall _ _)Partials value(nth_error_In _ _ Found)). }
     rewrite Zero,Original in Candidate;inversion Candidate;subst candidate.
     exists reference;split;[reflexivity|].
     split;apply floating_budget_exact;[apply original_guarded_fp16_budget_nonnegative|apply floating_result_equiv_refl;exact Valid
     |apply original_guarded_fp16_budget_nonnegative|apply floating_result_equiv_refl;exact Valid].
   + destruct(actual_published_leader_folds _ _ _ _ _ _ _ _ _ _ _ _ _ PA FA Published)as[Fold Flags].
     destruct((leader_true_collective_guards(product_cap:=product_cap)) _ _ _ Traces Flags)as[AllTrue Guarded].
     pose proof((actual_collective_true_derives_all_headroom(product_cap:=product_cap)) _ _ _ _ _ _ Positive Length Count Complete Identity Traces Flags)as Guards.
     destruct((actual_true_all_lane_original_partition(product_cap:=product_cap)) _ _ _ _ _ Positive Length Complete Guarded Identity)
     as(Terms&Partition&Order&PartitionCount&Sum&Norm).
     set(original:=immutable_source_values(source_half_term_lookup(original_operand_lookup source_samples))(S count))in *.
     set(chunks:=actual_source_term_chunks(original_operand_lookup source_samples)samples)in *.
     assert(OriginalLength:length original=S count).
     { unfold original,immutable_source_values;rewrite length_map,length_seq;reflexivity. }
     assert(OriginalNonempty:original<>[]).
     { intro Empty;rewrite Empty in OriginalLength;discriminate. }
     assert(ActualTerms:half_dot_terms half_binding_units source_samples=Some original).
     { rewrite<-Reconstructed;exact Terms. }
     assert(SourceGuard:dot_trace_guardb Binary32 DotFP32(length source_samples)(half_dot_term_norm original)=true).
     { rewrite SourceLength,original_and_reduction_norm_agree;apply Guards;exact _. }
     assert(SourceOut:dot_trace_guardb Binary16 DotFP32(length source_samples)(half_dot_term_norm original)=true).
     { rewrite SourceLength,original_and_reduction_norm_agree;apply Guards;exact _. }
     assert(Witnesses:Forall2(local_fp32_reduction_witness iw)chunks(map fst published)).
     { eapply(actual_collective_local_witnesses(product_cap:=product_cap));try eassumption;rewrite OriginalLength;apply Guards;exact _. }
     assert(ChunksLength:length chunks=lanes)by(unfold chunks,actual_source_term_chunks;rewrite length_map;exact Length).
     assert(Guard:dot_trace_guardb Binary32 DotFP32(length original)(reduction_terms_norm original)=true)by(rewrite OriginalLength;apply Guards;exact _).
     assert(Out:dot_trace_guardb Binary16 DotFP32(length original)(reduction_terms_norm original)=true)by(rewrite OriginalLength;apply Guards;exact _).
     destruct(balanced_leader_stored_output_relation iw lanes plan tail local_fp32_zero source_samples source_result
      (FloatingBinding(FloatBits Binary16 reference))original chunks(map fst published)result candidate
      Source ActualTerms ltac:(reflexivity)OriginalNonempty SourceGuard SourceOut Original Plan ChunksLength Order Witnesses Tree Guard Out Candidate)
     as[reference_bits[actual[Reference[Actual Bound]]]].
     inversion Reference;subst reference_bits.
     assert(SourceTerms:source_half_dot_terms source_samples=Some original)by(rewrite source_half_terms_use_actual_units;exact ActualTerms).
     assert(Budget:original_guarded_fp16_budget source_samples=dot_output_budget DotFP16(S count)(half_dot_term_norm original)).
     { unfold original_guarded_fp16_budget,source_half_dot_finiteb,source_half_dot_norm,source_half_dot_count.
       rewrite SourceTerms;cbn[option_map];rewrite SourceLength;reflexivity. }
     exists actual;split;[exact Actual|];cbn[actual_flag_error_contribution];rewrite Budget;rewrite SourceLength in Bound;split;exact Bound.
 - exists reference;split;[exact Selected|].
   cbn[actual_flag_error_contribution];split;apply floating_budget_exact;[lia|apply floating_result_equiv_refl;exact Valid
   |apply original_guarded_fp16_budget_nonnegative|apply floating_result_equiv_refl;exact Valid].
Qed.
Theorem actual_tree_output_from_original_collector_meets_fp16_recipe {product_cap:half_product_cap}:forall plan count form source_fuel iw cfg context source_parent induction carry source_memory source_samples
 owner memory partial_view flag_view lanes samples published tail source_result reference result flag candidate,
 balanced_reduction_plan lanes=Some plan->
 collect_original_half_dot_operand_prefixes count form source_fuel iw cfg context source_parent induction carry 0 source_memory=Returned source_samples->
 dense_owned_word_access iw cfg owner memory partial_view(Z.of_nat lanes)->dense_owned_word_access iw cfg owner memory flag_view(Z.of_nat lanes)->
 (0<lanes)%nat->length samples=lanes->capacity_product_guardb product_cap count=true->
 (forall lane,(lane<lanes)%nat->actual_lane_complete_indices lanes count lane(nth lane samples[]))->
 Forall(source_half_operand_identity(original_operand_lookup source_samples))samples->Forall2((actual_local_published_trace (product_cap:=product_cap)) iw)samples published->
 published_leader_fold_trace iw cfg owner memory partial_view flag_view(Z.of_nat lanes)0 local_fp32_zero true published result flag->
 half_dot_fold_trace iw tail local_fp32_zero source_samples source_result->
 eval_floating iw(FloatTruncate NearestEven)[source_result]=Returned(FloatingBinding(FloatBits Binary16 reference))->floating_raw_valid Binary16 reference->
 (if flag then exists tree_sum,eval_partial_reduction_plan iw(map fst published)plan=Returned tree_sum/\
 eval_floating iw(FloatTruncate NearestEven)[tree_sum]=Returned candidate else candidate=FloatingBinding(FloatBits Binary16 reference))->
 exists actual,candidate=FloatingBinding(FloatBits Binary16 actual) /\
 floating_budget_equiv Binary16(actual_flag_error_contribution flag source_samples)reference actual /\
 floating_budget_equiv Binary16(original_guarded_fp16_budget source_samples)reference actual.
Proof.
 intros plan count form source_fuel iw cfg context source_parent induction carry source_memory source_samples owner memory partial_view flag_view lanes samples published
 tail source_result reference result flag candidate Plan Collected PA FA Positive Length Count Complete Identity Traces Published Source Original Valid Selected.
 destruct(actual_original_operand_lookup_reconstructs_samples count form source_fuel iw cfg context source_parent induction carry source_memory source_samples Collected)as[Reconstructed SourceLength].
 eapply (actual_tree_output_meets_original_fp16_recipe (product_cap:=product_cap));[exact Plan|exact PA|exact FA|exact Positive|exact Length|exact Count|exact Complete|exact Identity|
 exact Traces|exact Published|exact Reconstructed|exact SourceLength|exact Source|exact Original|exact Valid|exact Selected].
Qed.
