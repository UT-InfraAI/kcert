(** Actual successful lane traces identify the complete stable source bucket. *)
From Stdlib Require Import Lists.List Sorting.Permutation Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Analyses Require Import base.StridedReductionPartition.
From Kcert.Analyses Require Import halfdot.FP32LocalTrace.
From Kcert.Analyses Require Import execution.StridedReductionIteration.
Import ListNotations.
Open Scope Z_scope.
Definition actual_lane_indices(samples:local_fp32_samples) := map(fun sample=>Z.to_nat(fst sample))samples.
Lemma actual_lane_indices_length : forall samples,length(actual_lane_indices samples)=length samples.
Proof. intros;apply length_map. Qed.
Theorem actual_sample_progression_runtime_indices : forall start stride samples,
 local_fp32_sample_indices start stride samples ->forall upper,
 0<=start ->0<=upper ->0<=stride ->Forall(fun sample=>fst sample<upper)samples ->
 actual_lane_indices samples=strided_runtime_indices(length samples)(Z.to_nat start)(Z.to_nat upper)(Z.to_nat stride).
Proof.
 intros start stride samples Indices;induction Indices;intros upper Start Upper Stride Bounds.
 - reflexivity.
 - inversion Bounds as[|head tail Active Later];subst.
   cbn[actual_lane_indices map fst length strided_runtime_indices].
   assert(Head:(Z.to_nat start<?Z.to_nat upper)%nat=true).
   { apply Nat.ltb_lt;apply(proj1(Z2Nat.inj_lt start upper Start Upper));exact Active. }
   rewrite Head;f_equal.
   rewrite <-Z2Nat.inj_add by assumption.
   apply IHIndices;try assumption;lia.
Qed.
Theorem actual_lane_indices_are_source_bucket : forall lanes count lane samples,
 (0<lanes)%nat ->(lane<lanes)%nat ->
 local_fp32_sample_indices(Z.of_nat lane)(Z.of_nat lanes)samples ->
 Forall(fun sample=>fst sample<Z.of_nat count)samples ->
 Z.of_nat count<=Z.of_nat lane+Z.of_nat(length samples)*Z.of_nat lanes ->
 actual_lane_indices samples=nth lane(strided_reduction_indices lanes count)[].
Proof.
 intros lanes count lane samples Positive Lane Indices Bounds Stop.
 rewrite(actual_sample_progression_runtime_indices _ _ _ Indices(Z.of_nat count))by(try assumption;lia).
 rewrite !Nat2Z.id;apply strided_runtime_indices_are_source_lane;try assumption.
 apply Nat2Z.inj_le;rewrite Nat2Z.inj_add,Nat2Z.inj_mul;exact Stop.
Qed.
Definition actual_lane_complete_indices lanes count lane samples :=
 local_fp32_sample_indices(Z.of_nat lane)(Z.of_nat lanes)samples /\
 Forall(fun sample=>fst sample<Z.of_nat count)samples /\
 Z.of_nat count<=Z.of_nat lane+Z.of_nat(length samples)*Z.of_nat lanes.
Theorem actual_lane_indices_complete_members : forall lanes count lane samples index,
 (0<lanes)%nat ->(lane<lanes)%nat ->actual_lane_complete_indices lanes count lane samples ->
 (In index(actual_lane_indices samples)<->(index<count)%nat /\(index mod lanes=lane)%nat).
Proof.
 intros lanes count lane samples index Positive Lane(Indices&Bounds&Stop).
 rewrite(actual_lane_indices_are_source_bucket _ _ _ _ Positive Lane Indices Bounds Stop).
 apply strided_reduction_lane_index;assumption.
Qed.
Definition actual_all_lane_indices(samples:list local_fp32_samples) := map actual_lane_indices samples.
Theorem actual_all_lanes_are_source_partition : forall lanes count samples,
 (0<lanes)%nat ->length samples=lanes ->
 (forall lane,(lane<lanes)%nat ->actual_lane_complete_indices lanes count lane(nth lane samples[]))->
 actual_all_lane_indices samples=strided_reduction_indices lanes count.
Proof.
 intros lanes count samples Positive Length Actual.
 apply nth_ext with(d:=[])(d':=[]).
 - unfold actual_all_lane_indices,strided_reduction_indices;rewrite length_map,reduction_bucket_partition_length;exact Length.
 - intros lane Bound;unfold actual_all_lane_indices,strided_reduction_indices in Bound;rewrite ?length_map,?reduction_bucket_partition_length,?Length in Bound.
   unfold actual_all_lane_indices.
   rewrite map_nth with(f:=actual_lane_indices)(d:=[])by(rewrite Length;exact Bound).
   assert(Lane:(lane<lanes)%nat)by(rewrite <-Length;exact Bound).
   destruct(Actual lane Lane)as(Indices&Bounds&Stop).
   apply actual_lane_indices_are_source_bucket;assumption.
Qed.
Theorem actual_all_lanes_cover_source_once : forall lanes count samples,
 (0<lanes)%nat ->length samples=lanes ->
 (forall lane,(lane<lanes)%nat ->actual_lane_complete_indices lanes count lane(nth lane samples[]))->
 Permutation(seq 0 count)(concat(actual_all_lane_indices samples)) /\NoDup(concat(actual_all_lane_indices samples)).
Proof.
 intros;rewrite(actual_all_lanes_are_source_partition _ _ _ H H0 H1);split;
 [apply strided_reduction_indices_complete|apply strided_reduction_indices_unique];exact H.
Qed.
Theorem actual_nonnegative_lane_indices_source_bucket : forall lane upper stride samples,
 0<=lane ->0<=upper ->0<stride ->lane<stride ->
 local_fp32_sample_indices lane stride samples ->Forall(fun sample=>fst sample<upper)samples ->
 upper<=lane+Z.of_nat(length samples)*stride ->
 actual_lane_indices samples=nth(Z.to_nat lane)(strided_reduction_indices(Z.to_nat stride)(Z.to_nat upper))[].
Proof.
 intros lane upper stride samples Lane0 Upper0 Positive Lane Indices Bounds Stop.
 apply actual_lane_indices_are_source_bucket.
 - assert(0<Z.to_nat stride)%nat by(apply(proj1(Z2Nat.inj_lt 0 stride ltac:(lia)ltac:(lia)));exact Positive);exact H.
 - apply(proj1(Z2Nat.inj_lt lane stride Lane0 ltac:(lia)));exact Lane.
 - rewrite !Z2Nat.id by lia;exact Indices.
 - rewrite Z2Nat.id by exact Upper0;exact Bounds.
 - rewrite !Z2Nat.id by lia;exact Stop.
Qed.
