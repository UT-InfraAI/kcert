(** Complete actual published leader reduction meets the existing output policy. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding FloatingOps FloatingCompute FloatingNumericalBudget ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory Memref.
From Kcert.Spec.numerics Require Import HalfDotScalar HalfDotGuards FloatingUnits FlocqBridge FloatingArithmetic.
From Kcert.Spec.problem Require Import NumericalProfiles.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotFoldExecution halfdot.HalfDotNumericalTrace base.RoundedReductionTree.
From Kcert.Analyses.numerics Require Import FloatingReductionHeadroom.
From Kcert.Analyses Require Import halfdot.FP32LocalTrace.
From Kcert.Analyses Require Import halfdot.ActualLaneIndices.
From Kcert.Analyses Require Import halfdot.ImmutablePartitionCorrespondence.
From Kcert.Analyses Require Import halfdot.ActualHalfProductPartition.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
From Kcert.Analyses Require Import halfdot.LeaderFlags.
From Kcert.Analyses.numerics Require Import LeaderPartialArithmetic.
From Kcert.Domains.halfdot Require Import PublishedLeaderReads.
From Kcert.Domains.halfdot Require Import PublishedLeaderFold.
From Kcert.Analyses.numerics Require Import ActualLeaderCoupling.
From Kcert.Domains.halfdot Require Import LeaderExactFallback.
From Kcert.Analyses.numerics Require Import FP32LocalGuards ActualHalfProductPartitionNumerics.
From Kcert.Analyses.numerics Require Import PreciseFP32Headroom.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Theorem actual_complete_published_leader_output {product_cap:half_product_cap} : forall iw cfg owner memory partial_view flag_view lanes count samples published source
 tail source_result original result candidate,
 dense_owned_word_access iw cfg owner memory partial_view(Z.of_nat lanes) ->
 dense_owned_word_access iw cfg owner memory flag_view(Z.of_nat lanes) ->
 (0<lanes)%nat ->length samples=lanes ->(0<count)%nat ->
 (forall lane,(lane<lanes)%nat ->actual_lane_complete_indices lanes count lane(nth lane samples[])) ->
 Forall(source_half_operand_identity source)samples ->Forall2((actual_local_published_trace (product_cap:=product_cap)) iw)samples published ->
 published_leader_fold_trace iw cfg owner memory partial_view flag_view(Z.of_nat lanes)0 local_fp32_zero true published result true ->
 half_dot_fold_trace iw tail local_fp32_zero(immutable_source_operand_samples source(seq 0 count))source_result ->
 eval_floating iw(FloatTruncate NearestEven)[source_result]=Returned original ->
 dot_trace_guardb Binary32 DotFP32 count(half_dot_term_norm(immutable_source_values(source_half_term_lookup source)count))=true ->
 dot_trace_guardb Binary16 DotFP32 count(half_dot_term_norm(immutable_source_values(source_half_term_lookup source)count))=true ->
 dot_trace_guardb Binary32 DotFP32 count(reduction_terms_norm(immutable_source_values(source_half_term_lookup source)count))=true ->
 dot_trace_guardb Binary16 DotFP32 count(reduction_terms_norm(immutable_source_values(source_half_term_lookup source)count))=true ->
 eval_floating iw(FloatTruncate NearestEven)[result]=Returned candidate ->
 exists reference actual,original=FloatingBinding(FloatBits Binary16 reference) /\candidate=FloatingBinding(FloatBits Binary16 actual) /\
 floating_budget_equiv Binary16(dot_output_budget DotFP16 count(half_dot_term_norm(immutable_source_values(source_half_term_lookup source)count)))reference actual.
Proof.
 intros iw cfg owner memory partial_view flag_view lanes count samples published source tail source_result original result candidate
 PA FA Positive Length Nonempty Complete Identity Traces Published Source Original SourceGuard SourceOut Guard Out Candidate.
 destruct(actual_published_leader_folds _ _ _ _ _ _ _ _ _ _ _ _ _ PA FA Published)as[Fold Flags].
 destruct((actual_complete_collective_leader_tree (product_cap:=product_cap)) iw lanes count samples published source result Positive Length Complete Identity Traces Flags Fold Nonempty Guard)
 as[Terms[Partition[Order Tree]]].
 assert(Count:length(immutable_source_values(source_half_term_lookup source)count)=count).
 { unfold immutable_source_values;rewrite length_map,length_seq;reflexivity. }
 assert(SampleCount:length(immutable_source_operand_samples source(seq 0 count))=count).
 { unfold immutable_source_operand_samples;rewrite length_map,length_seq;reflexivity. }
 assert(Head:reference_below_overflow Binary16 NearestEven(numerical_binding_real result)=true).
 { eapply actual_seeded_fp32_tree_enclosing_output_headroom_precise with(total:=count)
   (norm:=reduction_terms_norm(immutable_source_values(source_half_term_lookup source)count));[exact Tree|lia| |exact Out].
   destruct(reduction_terms_permutation _ _ Order)as[Sum Norm];lia. }
 assert(Zero:float_binding_product_units local_fp32_zero=Some 0)by(vm_compute;reflexivity).
 assert(SG:dot_trace_guardb Binary32 DotFP32(length(immutable_source_operand_samples source(seq 0 count)))
 (half_dot_term_norm(immutable_source_values(source_half_term_lookup source)count))=true)by(rewrite SampleCount;exact SourceGuard).
 assert(SO:dot_trace_guardb Binary16 DotFP32(length(immutable_source_operand_samples source(seq 0 count)))
 (half_dot_term_norm(immutable_source_values(source_half_term_lookup source)count))=true)by(rewrite SampleCount;exact SourceOut).
 pose proof(actual_seeded_fp32_tree_stored_output_relation iw tail local_fp32_zero
 (immutable_source_operand_samples source(seq 0 count))source_result original
 (immutable_source_values(source_half_term_lookup source)count)(concat(actual_source_term_chunks source samples))(Nat.pred count)result candidate
 Source Terms Zero SG SO Original Order Tree Head Candidate)as Relation.
 rewrite SampleCount in Relation;exact Relation.
Qed.

Theorem actual_false_leader_original_fallback : forall iw tail samples(published:list(runtime_binding*bool)) source_result fallback_result original candidate,
 leader_flag_fold iw true(map snd published)false ->
 half_dot_left_extended tail<>half_dot_right_extended tail ->half_dot_carry tail<>half_dot_product tail ->
 half_dot_fold_trace iw tail local_fp32_zero samples source_result ->half_dot_fold_trace iw tail local_fp32_zero samples fallback_result ->
 eval_floating iw(FloatTruncate NearestEven)[source_result]=Returned original ->
 eval_floating iw(FloatTruncate NearestEven)[fallback_result]=Returned candidate ->candidate=original.
Proof.
 intros iw tail samples published source_result fallback_result original candidate Flags Extended Carry Source Fallback Original Candidate.
 exact(leader_complete_original_zero_fallback_exact iw tail samples source_result fallback_result original candidate
 Extended Carry Source Fallback Original Candidate).
Qed.
