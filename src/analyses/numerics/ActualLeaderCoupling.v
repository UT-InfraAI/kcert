(** Collective runtime flags and source partitions construct leader witnesses. *)
From Stdlib Require Import Lists.List Sorting.Permutation ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding FloatingOps FloatingCompute ExecutionOutcome.
From Kcert.Spec.numerics Require Import HalfDotScalar HalfDotGuards FloatingUnits.
From Kcert.Spec.problem Require Import NumericalProfiles.
From Kcert.Analyses Require Import base.RoundedReductionTree base.StridedReductionPartition halfdot.HalfDotNumericalTrace.
From Kcert.Analyses.numerics Require Import FloatingReductionHeadroom.
From Kcert.Analyses Require Import halfdot.FP32LocalTrace.
From Kcert.Analyses.numerics Require Import FP32LocalArithmetic.
From Kcert.Analyses Require Import halfdot.ActualLaneIndices.
From Kcert.Analyses Require Import halfdot.ImmutablePartitionCorrespondence.
From Kcert.Analyses Require Import halfdot.ActualHalfProductPartition.
From Kcert.Analyses Require Import halfdot.LeaderFlags.
From Kcert.Analyses.numerics Require Import LeaderPartialArithmetic.
From Kcert.Analyses.numerics Require Import FP32LocalGuards ActualHalfProductPartitionNumerics.
From Kcert.Analyses.numerics Require Import PreciseFP32Headroom.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Definition actual_local_published_trace {product_cap:half_product_cap} iw samples(published:runtime_binding*bool) :=
 (local_fp32_fold_trace (product_cap:=product_cap)) iw local_fp32_zero true samples(fst published)(snd published).
Definition actual_source_term_chunks source(samples:list local_fp32_samples) :=
 map(fun lane_samples=>map(source_half_term_lookup source)(actual_lane_indices lane_samples))samples.

Theorem collective_true_local_traces_are_guarded {product_cap:half_product_cap} : forall iw samples published,
 Forall2((actual_local_published_trace (product_cap:=product_cap)) iw)samples published ->Forall(fun item=>snd item=true)published ->
 Forall((actual_guarded_lane (product_cap:=product_cap)) iw)samples.
Proof.
 intros iw samples published Traces;induction Traces;intros Flags;[constructor|].
 inversion Flags as[|head tail Flag Rest];subst;constructor.
 - exists local_fp32_zero,true,(fst y);unfold actual_local_published_trace in H;rewrite Flag in H;exact H.
 - apply IHTraces;exact Rest.
Qed.
Theorem leader_true_collective_guards {product_cap:half_product_cap} : forall iw samples published,
 Forall2((actual_local_published_trace (product_cap:=product_cap)) iw)samples published ->leader_flag_fold iw true(map snd published)true ->
 Forall(fun item=>snd item=true)published /\Forall((actual_guarded_lane (product_cap:=product_cap)) iw)samples.
Proof.
 intros iw samples published Traces Flags.
 destruct(leader_flag_fold_true_all _ _ _ Flags)as[Initial TrueFlags].
 rewrite Forall_map in TrueFlags;split;[exact TrueFlags|eapply (collective_true_local_traces_are_guarded (product_cap:=product_cap));eassumption].
Qed.
Lemma original_partition_chunk_bounds : forall original chunks,
 Permutation original(concat chunks) ->
 Forall(fun terms=>(length terms<=length original)%nat /\reduction_terms_norm terms<=reduction_terms_norm original)chunks.
Proof.
 intros original chunks Order;pose proof(Permutation_length Order)as Count.
 destruct(reduction_terms_permutation _ _ Order)as[Sum Norm].
 apply Forall_forall;intros terms Member;destruct(in_split _ _ Member)as(before&after&Split).
 rewrite Split,concat_app in Count,Norm;cbn[concat]in Count,Norm.
 repeat rewrite length_app in Count;repeat rewrite reduction_terms_norm_append in Norm.
 pose proof(reduction_terms_norm_nonnegative(concat before));pose proof(reduction_terms_norm_nonnegative(concat after));split;lia.
Qed.
Theorem actual_collective_local_witnesses {product_cap:half_product_cap} : forall iw samples published source original,
 Forall2((actual_local_published_trace (product_cap:=product_cap)) iw)samples published ->Forall(fun item=>snd item=true)published ->
 Forall(source_half_operand_identity source)samples ->Permutation original(concat(actual_source_term_chunks source samples)) ->
 dot_trace_guardb Binary32 DotFP32(length original)(reduction_terms_norm original)=true ->
 Forall2(local_fp32_reduction_witness iw)(actual_source_term_chunks source samples)(map fst published).
Proof.
 intros iw samples published source original Traces Flags Identity Order Guard.
 pose proof(original_partition_chunk_bounds _ _ Order)as Bounds;clear Order.
 induction Traces;cbn[actual_source_term_chunks map];[constructor|].
 inversion Flags as[|head tail Flag RestFlags];subst.
 inversion Identity as[|head tail Lookup RestIdentity];subst.
 inversion Bounds as[|head tail[Count Norm]RestBounds];subst.
 constructor.
 - unfold actual_local_published_trace in H;rewrite Flag in H.
   destruct((actual_true_fold_original_terms (product_cap:=product_cap)) _ _ _ _ _ _ H Lookup)as[Terms[Caps[Products Defined]]].
   eapply (local_fp32_zero_enclosing_reduction (product_cap:=product_cap));eassumption.
 - apply IHTraces;assumption.
Qed.
Theorem actual_complete_collective_leader_tree {product_cap:half_product_cap} : forall iw lanes count samples published source result,
 (0<lanes)%nat ->length samples=lanes ->
 (forall lane,(lane<lanes)%nat ->actual_lane_complete_indices lanes count lane(nth lane samples[])) ->
 Forall(source_half_operand_identity source)samples ->Forall2((actual_local_published_trace (product_cap:=product_cap)) iw)samples published ->
 leader_flag_fold iw true(map snd published)true ->leader_partial_fold iw local_fp32_zero(map fst published)result ->
 (0<count)%nat ->
 dot_trace_guardb Binary32 DotFP32 count(reduction_terms_norm(immutable_source_values(source_half_term_lookup source)count))=true ->
 let original:=immutable_source_values(source_half_term_lookup source)count in
 let chunks:=actual_source_term_chunks source samples in
 half_dot_terms half_binding_units(immutable_source_operand_samples source(seq 0 count))=Some original /\
 chunks=strided_reduction_terms lanes original /\Permutation original(concat chunks) /\
 seeded_fp32_reduction_trace iw(concat chunks)(Nat.pred count)result.
Proof.
 intros iw lanes count samples published source result Positive Length Complete Identity Traces Flags Fold Nonempty Guard;cbn zeta.
 destruct((leader_true_collective_guards (product_cap:=product_cap)) _ _ _ Traces Flags)as[TrueFlags Guarded].
 destruct((actual_true_all_lane_original_partition (product_cap:=product_cap)) _ _ _ _ _ Positive Length Complete Guarded Identity)
 as(Terms&Partition&Order&Count&Sum&Norm).
 assert(OriginalLength:length(immutable_source_values(source_half_term_lookup source)count)=count).
 { unfold immutable_source_values;rewrite length_map,length_seq;reflexivity. }
 assert(Witnesses:Forall2(local_fp32_reduction_witness iw)(actual_source_term_chunks source samples)(map fst published)).
 { eapply (actual_collective_local_witnesses (product_cap:=product_cap));try eassumption;rewrite OriginalLength;exact Guard. }
 repeat split;try assumption.
 rewrite <-OriginalLength.
 eapply leader_actual_nonempty_join_count;try eassumption.
 - intros Empty;rewrite Empty in OriginalLength;cbn in OriginalLength;lia.
 - rewrite OriginalLength;exact Guard.
Qed.
