(** Finite source-index lookup fixes the values of complete actual lane lists.
    The compiler proves lookup identity by transporting the original prefix. *)
From Stdlib Require Import Lists.List Sorting.Permutation Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Analyses Require Import base.StridedReductionPartition base.RoundedReductionTree.
From Kcert.Analyses Require Import halfdot.FP32LocalTrace.
From Kcert.Analyses Require Import halfdot.ActualLaneIndices.
Import ListNotations.
Open Scope nat_scope.
Lemma reduction_bucket_insert_map : forall A B(f:A->B)lane item buckets,
 map(map f)(reduction_bucket_insert lane item buckets)=reduction_bucket_insert lane(f item)(map(map f)buckets).
Proof.
 intros A B f lane;induction lane;intros item[|first rest];cbn;try reflexivity;rewrite IHlane;reflexivity.
Qed.
Lemma reduction_bucket_partition_map : forall A B(f:A->B)owner mapped_owner lanes items,
 (forall item,mapped_owner(f item)=owner item)->
 reduction_bucket_partition mapped_owner lanes(map f items)=map(map f)(reduction_bucket_partition owner lanes items).
Proof.
 intros A B f owner mapped_owner lanes items Owners;induction items;cbn.
 - rewrite map_repeat;reflexivity.
 - rewrite Owners,IHitems,reduction_bucket_insert_map;reflexivity.
Qed.
Lemma combine_items_with_their_map : forall A B(f:A->B)items,
 combine items(map f items)=map(fun item=>(item,f item))items.
Proof. intros A B f items;induction items;cbn;[reflexivity|rewrite IHitems;reflexivity]. Qed.
Definition immutable_source_values {A}(lookup:nat->A)count := map lookup(seq 0 count).
Theorem immutable_source_partition_by_index : forall A(lookup:nat->A)lanes count,
 strided_reduction_terms lanes(immutable_source_values lookup count)=map(map lookup)(strided_reduction_indices lanes count).
Proof.
 intros A lookup lanes count;unfold strided_reduction_terms,immutable_source_values,strided_reduction_indices.
 rewrite length_map,length_seq,combine_items_with_their_map.
 rewrite(reduction_bucket_partition_map nat(nat*A)(fun index=>(index,lookup index))
 (fun index=>index mod lanes)(fun indexed=>fst indexed mod lanes)lanes(seq 0 count)ltac:(reflexivity)).
 rewrite map_map;apply map_ext;intros bucket;rewrite map_map;reflexivity.
Qed.
Theorem immutable_source_lane_by_index : forall A(lookup:nat->A)lanes count lane,
 nth lane(strided_reduction_terms lanes(immutable_source_values lookup count))[]=
 map lookup(nth lane(strided_reduction_indices lanes count)[]).
Proof.
 intros;rewrite immutable_source_partition_by_index;rewrite map_nth with(d:=[]);reflexivity.
Qed.
Definition actual_sample_lookup_identity {A}(extract:Z*(RuntimeBinding.runtime_binding*(RuntimeBinding.runtime_binding*RuntimeBinding.runtime_binding))->A)
 (lookup:nat->A)(samples:local_fp32_samples) :=
 Forall(fun sample=>extract sample=lookup(Z.to_nat(fst sample)))samples.
Theorem actual_sample_values_follow_index_lookup : forall A extract(lookup:nat->A)samples,
 actual_sample_lookup_identity extract lookup samples ->map extract samples=map lookup(actual_lane_indices samples).
Proof.
 intros A extract lookup samples Identity;induction Identity;cbn[actual_lane_indices map];[reflexivity|].
 rewrite H,IHIdentity;reflexivity.
Qed.
Theorem actual_lane_values_match_source_bucket : forall A extract(lookup:nat->A)lanes count lane samples,
 0<lanes ->lane<lanes ->actual_lane_complete_indices lanes count lane samples ->
 actual_sample_lookup_identity extract lookup samples ->
 map extract samples=nth lane(strided_reduction_terms lanes(immutable_source_values lookup count))[].
Proof.
 intros A extract lookup lanes count lane samples Positive Lane(Indices&Bounds&Stop)Identity.
 rewrite(actual_sample_values_follow_index_lookup _ _ _ _ Identity).
 rewrite(actual_lane_indices_are_source_bucket _ _ _ _ Positive Lane Indices Bounds Stop).
 symmetry;apply immutable_source_lane_by_index.
Qed.
Theorem actual_all_lane_values_are_source_partition : forall A extract(lookup:nat->A)lanes count samples,
 0<lanes ->length samples=lanes ->
 (forall lane,lane<lanes ->actual_lane_complete_indices lanes count lane(nth lane samples[]))->
 Forall(actual_sample_lookup_identity extract lookup)samples ->
 map(map extract)samples=strided_reduction_terms lanes(immutable_source_values lookup count).
Proof.
 intros A extract lookup lanes count samples Positive Length Complete Identity.
 rewrite immutable_source_partition_by_index,<- (actual_all_lanes_are_source_partition _ _ _ Positive Length Complete).
 unfold actual_all_lane_indices;rewrite map_map.
 clear Length Complete Positive;induction Identity;cbn;[reflexivity|].
 rewrite(actual_sample_values_follow_index_lookup _ _ _ _ H),IHIdentity;reflexivity.
Qed.
Theorem actual_all_lane_values_preserve_source : forall A extract(lookup:nat->A)lanes count samples,
 0<lanes ->length samples=lanes ->
 (forall lane,lane<lanes ->actual_lane_complete_indices lanes count lane(nth lane samples[]))->
 Forall(actual_sample_lookup_identity extract lookup)samples ->
 Permutation(immutable_source_values lookup count)(concat(map(map extract)samples)).
Proof.
 intros;rewrite(actual_all_lane_values_are_source_partition _ _ _ _ _ _ H H0 H1 H2).
 apply strided_reduction_terms_complete;exact H.
Qed.
Theorem actual_lane_term_count_norm_containment : forall (lookup:nat->Z)lanes count lane samples,
 0<lanes ->lane<lanes ->actual_lane_complete_indices lanes count lane samples ->
 (length(map lookup(actual_lane_indices samples))<=length(immutable_source_values lookup count)) /\
 (reduction_terms_norm(map lookup(actual_lane_indices samples))<=reduction_terms_norm(immutable_source_values lookup count))%Z.
Proof.
 intros lookup lanes count lane samples Positive Lane(Indices&Bounds&Stop).
 rewrite(actual_lane_indices_are_source_bucket _ _ _ _ Positive Lane Indices Bounds Stop),<-immutable_source_lane_by_index.
 apply strided_reduction_lane_bounds;assumption.
Qed.
