(** Actual canonical branch traces satisfy the original FP16 recipe. The
    collective cap derives every fast-path headroom premise. False flags keep
    the full original result, with zero actual contribution. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding FloatingOps FloatingCompute FloatingResult FloatingNumericalBudget ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory Memref.
From Kcert.Spec.problem Require Import NumericalProfiles.
From Kcert.Analyses Require Import halfdot.HalfDotFoldExecution halfdot.HalfDotNumericalTrace halfdot.HalfDotSourceContextTrace halfdot.FP32LocalTrace halfdot.ActualLaneIndices halfdot.ImmutablePartitionCorrespondence halfdot.ActualHalfProductPartition halfdot.LeaderFlags.
From Kcert.Domains.halfdot Require Import PublishedLeaderFold.
From Kcert.Analyses Require Import halfdot.OriginalOperandLookup halfdot.OriginalOperandReconstruction.
From Kcert.Spec.numerics Require Import HalfDotScalar.
From Kcert.Analyses.numerics Require Import ActualLeaderCoupling ActualHalfProductPartitionNumerics LeaderPartialArithmetic FP32LocalGuards.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
From Kcert.Numerics.output Require Import PublishedParallelPolicy.
From Kcert.Numerics.output Require Import EmptyPublishedOutput.
From Kcert.Analyses Require Import halfdot.CapacityDotHeadroom.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Lemma actual_empty_collective_leader_is_positive_zero {product_cap:half_product_cap}:forall iw cfg owner memory partial_view flag_view lanes samples published result flag,
 dense_owned_word_access iw cfg owner memory partial_view(Z.of_nat lanes)->
 dense_owned_word_access iw cfg owner memory flag_view(Z.of_nat lanes)->length samples=lanes->
 (forall lane,(lane<lanes)%nat->actual_lane_complete_indices lanes 0 lane(nth lane samples[]))->
 Forall2((actual_local_published_trace (product_cap:=product_cap)) iw)samples published->
 published_leader_fold_trace iw cfg owner memory partial_view flag_view(Z.of_nat lanes)0 local_fp32_zero true published result flag->
 result=local_fp32_zero /\flag=true.
Proof.
 intros iw cfg owner memory partial_view flag_view lanes samples published result flag PA FA Length Complete Traces Published.
 pose proof(actual_zero_count_all_lanes_have_no_samples _ _ Length Complete)as Empty.
 pose proof((actual_zero_count_published_values (product_cap:=product_cap)) _ _ _ Empty Traces)as Values.
 destruct(actual_published_leader_folds _ _ _ _ _ _ _ _ _ _ _ _ _ PA FA Published)as[Fold Flags].
 assert(Partials:Forall(fun partial=>partial=local_fp32_zero)(map fst published)).
 { apply Forall_map;eapply Forall_impl;[|exact Values];intros[partial valid]Equal;inversion Equal;reflexivity. }
 split;[eapply actual_all_zero_leader_fold;[exact Partials|exact Fold]|].
 rewrite(leader_flag_fold_conjunction _ _ _ _ Flags);cbn.
 apply forallb_forall;intros valid Member;apply in_map_iff in Member as[[partial actual][Equal Member]];cbn in Equal;subst valid.
 apply Forall_forall with(x:=(partial,actual))in Values;[|exact Member];inversion Values;reflexivity.
Qed.
Theorem actual_canonical_output_meets_original_fp16_recipe {product_cap:half_product_cap}:forall iw cfg owner memory partial_view flag_view lanes count samples published source_samples
 tail source_result reference result flag candidate,
 dense_owned_word_access iw cfg owner memory partial_view(Z.of_nat lanes)->
 dense_owned_word_access iw cfg owner memory flag_view(Z.of_nat lanes)->(0<lanes)%nat->length samples=lanes->capacity_product_guardb product_cap count=true->
 (forall lane,(lane<lanes)%nat->actual_lane_complete_indices lanes count lane(nth lane samples[]))->
 Forall(source_half_operand_identity(original_operand_lookup source_samples))samples->Forall2((actual_local_published_trace (product_cap:=product_cap)) iw)samples published->
 published_leader_fold_trace iw cfg owner memory partial_view flag_view(Z.of_nat lanes)0 local_fp32_zero true published result flag->
 immutable_source_operand_samples(original_operand_lookup source_samples)(seq 0 count)=source_samples->length source_samples=count->
 half_dot_fold_trace iw tail local_fp32_zero source_samples source_result->
 eval_floating iw(FloatTruncate NearestEven)[source_result]=Returned(FloatingBinding(FloatBits Binary16 reference))->floating_raw_valid Binary16 reference->
 (if flag then eval_floating iw(FloatTruncate NearestEven)[result]=Returned candidate else candidate=FloatingBinding(FloatBits Binary16 reference))->
 exists actual,candidate=FloatingBinding(FloatBits Binary16 actual) /\
 floating_budget_equiv Binary16(actual_flag_error_contribution flag source_samples)reference actual /\
 floating_budget_equiv Binary16(original_guarded_fp16_budget source_samples)reference actual.
Proof.
 intros iw cfg owner memory partial_view flag_view lanes count samples published source_samples tail source_result reference result flag candidate
 PA FA Positive Length Count Complete Identity Traces Published Reconstructed SourceLength Source Original Valid Selected.
 destruct flag.
 - destruct count as[|count].
   + assert(SourceEmpty:source_samples=[])by(apply length_zero_iff_nil;exact SourceLength).
     subst source_samples;inversion Source;subst source_result.
     destruct((actual_empty_collective_leader_is_positive_zero (product_cap:=product_cap)) _ _ _ _ _ _ _ _ _ _ _ PA FA Length Complete Traces Published)as[Result Flag];subst result.
     rewrite Original in Selected;inversion Selected;subst candidate.
     exists reference;split;[reflexivity|].
     split;apply floating_budget_exact;[apply original_guarded_fp16_budget_nonnegative|apply floating_result_equiv_refl;exact Valid
     |apply original_guarded_fp16_budget_nonnegative|apply floating_result_equiv_refl;exact Valid].
   + assert(SourceTrace:half_dot_fold_trace iw tail local_fp32_zero
       (immutable_source_operand_samples(original_operand_lookup source_samples)(seq 0(S count)))source_result).
     { rewrite Reconstructed;exact Source. }
     destruct((actual_published_output_fp16_from_derived_guards (product_cap:=product_cap)) iw cfg owner memory partial_view flag_view lanes(S count)samples published
      (original_operand_lookup source_samples)tail source_result(FloatingBinding(FloatBits Binary16 reference))result candidate
      PA FA Positive Length (conj (Nat.lt_0_succ count) Count)Complete Identity Traces Published SourceTrace Original Selected)
     as(original_raw&actual&Reference&Candidate&Bound).
     inversion Reference;subst original_raw.
     destruct(actual_published_leader_folds _ _ _ _ _ _ _ _ _ _ _ _ _ PA FA Published)as[Fold Flags].
     destruct((leader_true_collective_guards (product_cap:=product_cap)) _ _ _ Traces Flags)as[AllTrue Guarded].
     destruct((actual_true_all_lane_original_partition (product_cap:=product_cap)) _ _ _ _ _ Positive Length Complete Guarded Identity)as[Terms Rest].
     assert(SourceTerms:source_half_dot_terms source_samples=
      Some(immutable_source_values(source_half_term_lookup(original_operand_lookup source_samples))(S count))).
     { rewrite source_half_terms_use_actual_units;rewrite <-Reconstructed at 1;exact Terms. }
     assert(Budget:original_guarded_fp16_budget source_samples=
      dot_output_budget DotFP16(S count)(half_dot_term_norm(immutable_source_values(source_half_term_lookup(original_operand_lookup source_samples))(S count)))).
     { unfold original_guarded_fp16_budget,source_half_dot_finiteb,source_half_dot_norm,source_half_dot_count.
       rewrite SourceTerms;cbn[option_map];rewrite SourceLength;reflexivity. }
     exists actual;split;[exact Candidate|];cbn[actual_flag_error_contribution];rewrite Budget;split;exact Bound.
 - exists reference;split;[exact Selected|].
   cbn[actual_flag_error_contribution];split;apply floating_budget_exact;[lia|apply floating_result_equiv_refl;exact Valid
    |apply original_guarded_fp16_budget_nonnegative|apply floating_result_equiv_refl;exact Valid].
Qed.
Theorem actual_canonical_output_from_original_collector_meets_fp16_recipe {product_cap:half_product_cap}:forall count form source_fuel iw cfg context source_parent induction carry source_memory source_samples
 owner memory partial_view flag_view lanes samples published tail source_result reference result flag candidate,
 collect_original_half_dot_operand_prefixes count form source_fuel iw cfg context source_parent induction carry 0 source_memory=Returned source_samples->
 dense_owned_word_access iw cfg owner memory partial_view(Z.of_nat lanes)->dense_owned_word_access iw cfg owner memory flag_view(Z.of_nat lanes)->
 (0<lanes)%nat->length samples=lanes->capacity_product_guardb product_cap count=true->
 (forall lane,(lane<lanes)%nat->actual_lane_complete_indices lanes count lane(nth lane samples[]))->
 Forall(source_half_operand_identity(original_operand_lookup source_samples))samples->Forall2((actual_local_published_trace (product_cap:=product_cap)) iw)samples published->
 published_leader_fold_trace iw cfg owner memory partial_view flag_view(Z.of_nat lanes)0 local_fp32_zero true published result flag->
 half_dot_fold_trace iw tail local_fp32_zero source_samples source_result->
 eval_floating iw(FloatTruncate NearestEven)[source_result]=Returned(FloatingBinding(FloatBits Binary16 reference))->floating_raw_valid Binary16 reference->
 (if flag then eval_floating iw(FloatTruncate NearestEven)[result]=Returned candidate else candidate=FloatingBinding(FloatBits Binary16 reference))->
 exists actual,candidate=FloatingBinding(FloatBits Binary16 actual) /\
 floating_budget_equiv Binary16(actual_flag_error_contribution flag source_samples)reference actual /\
 floating_budget_equiv Binary16(original_guarded_fp16_budget source_samples)reference actual.
Proof.
 intros count form source_fuel iw cfg context source_parent induction carry source_memory source_samples owner memory partial_view flag_view lanes samples published
 tail source_result reference result flag candidate Collected PA FA Positive Length Count Complete Identity Traces Published Source Original Valid Selected.
 destruct(actual_original_operand_lookup_reconstructs_samples count form source_fuel iw cfg context source_parent induction carry source_memory source_samples Collected)as[Reconstructed SourceLength].
 eapply (actual_canonical_output_meets_original_fp16_recipe (product_cap:=product_cap));[exact PA|exact FA|exact Positive|exact Length|exact Count|exact Complete|exact Identity|
 exact Traces|exact Published|exact Reconstructed|exact SourceLength|exact Source|exact Original|exact Valid|exact Selected].
Qed.
