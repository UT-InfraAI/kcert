(** Connect the executing warp to the original scalar fold's index domain.
    Index ownership is derived from the actual positive-stride loop lists. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.machine Require Import I32Subgroup.
From Kcert.Analyses.base Require Import StridedReductionPartition.
From Kcert.Analyses.execution Require Import StridedReductionIteration.
From Kcert.Analyses.integer Require Import I32SubgroupArithmetic I32SubgroupExecution.
Import ListNotations.
Open Scope Z_scope.
Lemma subgroup_fold_append:forall first second initial,
 subgroup_i32_fold(first++second)initial=subgroup_i32_fold second(subgroup_i32_fold first initial).
Proof.
 induction first;intros;cbn;[|apply IHfirst].
 rewrite !subgroup_fold_sum,Z.add_mod_idemp_l by(unfold subgroup_i32_modulus;lia);reflexivity.
Qed.
Lemma subgroup_fold_add_initial:forall terms initial,
 subgroup_i32_fold terms initial=subgroup_i32_add initial(subgroup_i32_fold terms 0).
Proof.
 intros;rewrite !subgroup_fold_sum;unfold subgroup_i32_add;rewrite Z.add_0_l,Z.add_mod_idemp_r by(unfold subgroup_i32_modulus;lia);reflexivity.
Qed.
Lemma subgroup_fold_chunks:forall chunks,
 subgroup_i32_fold(map(fun terms=>subgroup_i32_fold terms 0)chunks)0=subgroup_i32_fold(concat chunks)0.
Proof.
 induction chunks as[|head rest IH];[reflexivity|].
 cbn [map concat subgroup_i32_fold];rewrite subgroup_fold_append.
 unfold subgroup_i32_add at 1;rewrite Z.add_0_l,subgroup_fold_canonical.
 rewrite (subgroup_fold_add_initial (map(fun terms=>subgroup_i32_fold terms 0)rest)(subgroup_i32_fold head 0)).
 rewrite (subgroup_fold_add_initial (concat rest)(subgroup_i32_fold head 0)).
 rewrite IH;reflexivity.
Qed.
Lemma subgroup_enumerate_nth:forall A(items:list A)default,
 map(fun lane=>nth lane items default)(seq 0(List.length items))=items.
Proof.
 intros A items;induction items as[|head rest IH];intros default;[reflexivity|].
 cbn [List.length seq map nth];f_equal.
 rewrite <-seq_shift,map_map;apply IH.
Qed.
Definition subgroup_source_indices count lane:=nth lane(strided_reduction_indices 32 count)[].
Lemma subgroup_source_rows:forall A(f:list nat->A)count,
 map(fun lane=>f(subgroup_source_indices count lane))subgroup_members=
 map f(strided_reduction_indices 32 count).
Proof.
 intros A f count;unfold subgroup_source_indices,subgroup_members.
 replace (seq 0 32) with(seq 0(List.length(strided_reduction_indices 32 count)))
  by (unfold strided_reduction_indices;rewrite reduction_bucket_partition_length;reflexivity).
 rewrite <-map_map,subgroup_enumerate_nth;reflexivity.
Qed.
Theorem subgroup_partitioned_value_exact:forall count term initial,
 subgroup_i32_add initial(subgroup_i32_fold(map(subgroup_partials(subgroup_source_indices count)term)subgroup_members)0)=
 subgroup_i32_fold(map term(seq 0 count))initial.
Proof.
 intros count term initial;rewrite (subgroup_fold_add_initial (map term(seq 0 count))initial);f_equal.
 unfold subgroup_partials;rewrite(subgroup_source_rows Z(fun row=>subgroup_i32_fold(map term row)0)).
 rewrite <-(map_map(map term)(fun row=>subgroup_i32_fold row 0)(strided_reduction_indices 32 count)).
 rewrite subgroup_fold_chunks,<-map_concat_reduction_buckets.
 apply subgroup_fold_permutation;apply Permutation_map;apply Permutation_sym,strided_reduction_indices_complete;lia.
Qed.
Theorem subgroup_published_refines_scalar_fold:forall count term state result initial,
 subgroup_reachable subgroup_full32 term(subgroup_initial(subgroup_source_indices count))state ->
 subgroup_published state=Some result ->
 subgroup_i32_add initial result=subgroup_i32_fold(map term(seq 0 count))initial.
Proof.
 intros count term state result initial Reach Published.
 rewrite(subgroup_publication_exact _ _ _ _ _ Reach Published);apply subgroup_partitioned_value_exact.
Qed.
Theorem subgroup_source_loop_indices:forall count lane,
 (lane<32)%nat ->strided_runtime_indices count lane count 32=subgroup_source_indices count lane.
Proof. intros;apply strided_runtime_source_count_fuel;lia. Qed.
Theorem subgroup_next_term_is_source:forall count term state lane index rest,
 subgroup_reachable subgroup_full32 term(subgroup_initial(subgroup_source_indices count))state ->(lane<32)%nat ->
 subgroup_control_at(subgroup_lanes state lane)=SubgroupLoop(index::rest) ->
 (index<count /\index mod 32=lane)%nat.
Proof.
 intros count term state lane index rest Reach Lane Control.
 destruct(subgroup_reachable_valid _ _ _ _ Reach)as[_ [Lanes _]].
 specialize(Lanes lane Lane);unfold subgroup_lane_valid in Lanes;rewrite Control in Lanes.
 destruct Lanes as[_ [Reads _]].
 apply(proj1(strided_reduction_lane_index 32 count lane index ltac:(lia)Lane)).
 unfold subgroup_source_indices in Reads;rewrite <-Reads;apply in_or_app;right;left;reflexivity.
Qed.
Theorem subgroup_complete_unique_reads:forall count term state,
 subgroup_reachable subgroup_full32 term(subgroup_initial(subgroup_source_indices count))state ->subgroup_finished state ->
 Permutation(seq 0 count)(concat(map(fun lane=>subgroup_reads(subgroup_lanes state lane))subgroup_members)) /\
 NoDup(concat(map(fun lane=>subgroup_reads(subgroup_lanes state lane))subgroup_members)).
Proof.
 intros count term state Reach Finished.
 assert(Reads:map(fun lane=>subgroup_reads(subgroup_lanes state lane))subgroup_members=
  map(subgroup_source_indices count)subgroup_members).
 { apply map_ext_in;intros lane Member;apply in_seq in Member.
   eapply subgroup_completed_reads;[exact Reach|exact Finished|lia]. }
 rewrite Reads;change(map(subgroup_source_indices count)subgroup_members) with
  (map(fun lane=>(fun row=>row)(subgroup_source_indices count lane))subgroup_members).
 rewrite subgroup_source_rows,map_id;split;[apply strided_reduction_indices_complete|apply strided_reduction_indices_unique];lia.
Qed.
Theorem subgroup_partitioned_complete:forall count term initial,
 exists actions final result,
 subgroup_run subgroup_full32 term actions(subgroup_initial(subgroup_source_indices count))=Some final /\
 subgroup_finished final /\subgroup_published final=Some result /\
 subgroup_i32_add initial result=subgroup_i32_fold(map term(seq 0 count))initial /\
 NoDup(concat(map(fun lane=>subgroup_reads(subgroup_lanes final lane))subgroup_members)).
Proof.
 intros count term initial.
 destruct(subgroup_initial_complete_exact(subgroup_source_indices count)term)as[actions[final[result[Run[Finished[Published Value]]]]]].
 assert(Reach:subgroup_reachable subgroup_full32 term(subgroup_initial(subgroup_source_indices count))final).
 { eapply subgroup_run_reachable;[constructor|exact Run]. }
 exists actions,final,result;split;[exact Run|split;[exact Finished|split;[exact Published|split]]].
 - rewrite Value;apply subgroup_partitioned_value_exact.
 - exact(proj2(subgroup_complete_unique_reads _ _ _ Reach Finished)).
Qed.
