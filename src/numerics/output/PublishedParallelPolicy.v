(** Actual collective flags retain the original finite guard and exact fallback. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding FloatingOps FloatingCompute FloatingNumericalBudget FloatingResult FloatingValue ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory Memref.
From Kcert.Spec.problem Require Import NumericalProfiles.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotFoldExecution halfdot.HalfDotNumericalTrace halfdot.HalfDotSourceContextTrace base.RoundedReductionTree halfdot.FP32LocalTrace halfdot.ActualLaneIndices halfdot.ImmutablePartitionCorrespondence halfdot.ActualHalfProductPartition halfdot.CappedDotHeadroom halfdot.LeaderFlags.
From Kcert.Domains.halfdot Require Import PublishedLeaderFold LeaderExactFallback.
From Kcert.Analyses Require Import halfdot.CapacityDotHeadroom.
From Kcert.Spec.numerics Require Import HalfDotScalar HalfDotGuards.
From Kcert.Analyses.numerics Require Import FP32LocalGuards ActualHalfProductPartitionNumerics ActualLeaderCoupling.
From Kcert.Numerics.output Require Import ActualPublishedOutput.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Lemma source_half_terms_use_actual_units :forall samples,
 source_half_dot_terms samples=half_dot_terms half_binding_units samples.
Proof. reflexivity. Qed.
Lemma original_and_reduction_norm_agree :forall terms,
 half_dot_term_norm terms=reduction_terms_norm terms.
Proof. induction terms;cbn;[reflexivity|rewrite IHterms;reflexivity]. Qed.
Theorem actual_collective_true_implies_original_finite {product_cap:half_product_cap} :forall iw lanes count samples published source,
 (0<lanes)%nat ->length samples=lanes ->
 (forall lane,(lane<lanes)%nat ->actual_lane_complete_indices lanes count lane(nth lane samples[]))->
 Forall(source_half_operand_identity source)samples ->Forall2((actual_local_published_trace (product_cap:=product_cap)) iw)samples published ->
 leader_flag_fold iw true(map snd published)true ->
 source_half_dot_finiteb(immutable_source_operand_samples source(seq 0 count))=true.
Proof.
 intros iw lanes count samples published source Positive Length Complete Identity Traces Flags.
 destruct((leader_true_collective_guards (product_cap:=product_cap)) _ _ _ Traces Flags)as[AllTrue Guarded].
 destruct((actual_true_all_lane_original_partition (product_cap:=product_cap)) _ _ _ _ _ Positive Length Complete Guarded Identity)
 as[Terms Rest].
 unfold source_half_dot_finiteb;rewrite source_half_terms_use_actual_units,Terms;reflexivity.
Qed.
Theorem actual_collective_true_derives_all_headroom {product_cap:half_product_cap} :forall iw lanes count samples published source,
 (0<lanes)%nat ->length samples=lanes ->capacity_product_guardb product_cap count=true ->
 (forall lane,(lane<lanes)%nat ->actual_lane_complete_indices lanes count lane(nth lane samples[]))->
 Forall(source_half_operand_identity source)samples ->Forall2((actual_local_published_trace (product_cap:=product_cap)) iw)samples published ->
 leader_flag_fold iw true(map snd published)true ->forall format `{floating_arithmetic_format format},
 dot_trace_guardb format DotFP32 count(reduction_terms_norm(immutable_source_values(source_half_term_lookup source)count))=true.
Proof.
 intros iw lanes count samples published source Positive Length Count Complete Identity Traces Flags format Harith.
 destruct((leader_true_collective_guards (product_cap:=product_cap)) _ _ _ Traces Flags)as[AllTrue Guarded].
 pose proof((actual_true_all_lane_original_product_caps (product_cap:=product_cap)) _ _ _ _ _ Positive Length Complete Guarded Identity)as Caps.
 assert(OriginalLength:length(immutable_source_values(source_half_term_lookup source)count)=count).
 { unfold immutable_source_values;rewrite length_map,length_seq;reflexivity. }
 pose proof(capacity_product_terms_headroom product_cap count _ Count ltac:(rewrite OriginalLength;lia) Caps)as [Half Full].
 rewrite OriginalLength in Half,Full;destruct format;try assumption;try discriminate Harith.
 unfold dot_trace_guardb in Half |- *.
 apply Bool.andb_true_iff in Half as [Nonnegative Limit].
 apply Bool.andb_true_iff;split;[exact Nonnegative|].
 apply Z.leb_le in Limit;apply Z.leb_le.
 assert (product_grid_maximum Binary16 <= product_grid_maximum BFloat16)
   by (vm_compute; discriminate).
 lia.
Qed.
Theorem actual_published_output_fp16_from_derived_guards {product_cap:half_product_cap} :forall iw cfg owner memory partial_view flag_view lanes count samples published source
 tail source_result original result candidate,
 dense_owned_word_access iw cfg owner memory partial_view(Z.of_nat lanes)->
 dense_owned_word_access iw cfg owner memory flag_view(Z.of_nat lanes)->
 (0<lanes)%nat ->length samples=lanes ->((0<count)%nat /\ capacity_product_guardb product_cap count=true) ->
 (forall lane,(lane<lanes)%nat ->actual_lane_complete_indices lanes count lane(nth lane samples[]))->
 Forall(source_half_operand_identity source)samples ->Forall2((actual_local_published_trace (product_cap:=product_cap)) iw)samples published ->
 published_leader_fold_trace iw cfg owner memory partial_view flag_view(Z.of_nat lanes)0 local_fp32_zero true published result true ->
 half_dot_fold_trace iw tail local_fp32_zero(immutable_source_operand_samples source(seq 0 count))source_result ->
 eval_floating iw(FloatTruncate NearestEven)[source_result]=Returned original ->
 eval_floating iw(FloatTruncate NearestEven)[result]=Returned candidate ->
 exists reference actual,original=FloatingBinding(FloatBits Binary16 reference) /\candidate=FloatingBinding(FloatBits Binary16 actual) /\
 floating_budget_equiv Binary16(dot_output_budget DotFP16 count(half_dot_term_norm(immutable_source_values(source_half_term_lookup source)count)))reference actual.
Proof.
 intros iw cfg owner memory partial_view flag_view lanes count samples published source tail source_result original result candidate
 PA FA Positive Length[Nonempty Count]Complete Identity Traces Published Source Original Candidate.
 destruct(actual_published_leader_folds _ _ _ _ _ _ _ _ _ _ _ _ _ PA FA Published)as[Fold Flags].
 pose proof((actual_collective_true_derives_all_headroom (product_cap:=product_cap)) _ _ _ _ _ _ Positive Length Count Complete Identity Traces Flags)as Guards.
 assert(SourceGuard:dot_trace_guardb Binary32 DotFP32 count(half_dot_term_norm(immutable_source_values(source_half_term_lookup source)count))=true)by(rewrite original_and_reduction_norm_agree;apply Guards;exact _).
 assert(SourceOutputGuard:dot_trace_guardb Binary16 DotFP32 count(half_dot_term_norm(immutable_source_values(source_half_term_lookup source)count))=true)by(rewrite original_and_reduction_norm_agree;apply Guards;exact _).
 exact((actual_complete_published_leader_output (product_cap:=product_cap)) iw cfg owner memory partial_view flag_view lanes count samples published source
 tail source_result original result candidate PA FA Positive Length Nonempty Complete Identity Traces Published Source Original
 SourceGuard SourceOutputGuard(Guards Binary32 _)(Guards Binary16 _)Candidate).
Qed.
Definition original_guarded_fp16_budget samples:=
 if source_half_dot_finiteb samples then
 match source_half_dot_norm samples with Some norm=>dot_output_budget DotFP16(source_half_dot_count samples)norm|None=>0 end
 else 0.
Definition actual_flag_error_contribution(flag:bool)samples:=if flag then original_guarded_fp16_budget samples else 0.
Lemma actual_false_flag_error_contribution :forall samples,actual_flag_error_contribution false samples=0.
Proof. reflexivity. Qed.
Theorem original_guarded_fp16_budget_nonnegative :forall samples,0<=original_guarded_fp16_budget samples.
Proof.
 intros samples;unfold original_guarded_fp16_budget.
 destruct(source_half_dot_finiteb samples)eqn:Finite;[|lia].
 destruct(source_half_dot_finite_norm _ Finite)as[terms[norm[Terms[Norm[Length[Nonnegative Rest]]]]]].
 rewrite Norm;apply dot_output_budget_nonnegative;exact(proj1 Rest).
Qed.
Theorem actual_full_original_fallback_zero_error :forall iw tail samples source_result fallback_result reference candidate,
 half_dot_left_extended tail<>half_dot_right_extended tail ->half_dot_carry tail<>half_dot_product tail ->
 half_dot_fold_trace iw tail local_fp32_zero samples source_result ->half_dot_fold_trace iw tail local_fp32_zero samples fallback_result ->
 eval_floating iw(FloatTruncate NearestEven)[source_result]=Returned(FloatingBinding(FloatBits Binary16 reference))->
 eval_floating iw(FloatTruncate NearestEven)[fallback_result]=Returned candidate ->
 floating_raw_valid Binary16 reference ->
 candidate=FloatingBinding(FloatBits Binary16 reference) /\floating_budget_equiv Binary16 0 reference reference.
Proof.
 intros iw tail samples source_result fallback_result reference candidate Extended Carry Source Fallback Original Candidate Valid.
 split;[exact(leader_complete_original_zero_fallback_exact iw tail samples source_result fallback_result
 (FloatingBinding(FloatBits Binary16 reference))candidate Extended Carry Source Fallback Original Candidate)|].
 apply floating_budget_exact;[lia|apply floating_result_equiv_refl;exact Valid].
Qed.
