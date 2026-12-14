(** * Source-indexed finite lane partitions for reduction passes.
    Bucket construction preserves each lane's original order. *)
From Stdlib Require Import Lists.List Sorting.Permutation Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Analyses Require Import base.RoundedReductionTree.
Import ListNotations.
Open Scope nat_scope.

Fixpoint reduction_bucket_insert {A:Type}(lane:nat)(item:A)(buckets:list(list A)) :=
  match lane,buckets with
  | O,first::rest => (item::first)::rest
  | S lane,first::rest => first::reduction_bucket_insert lane item rest
  | _,[] => []
  end.

Lemma reduction_bucket_insert_length : forall A lane(item:A)buckets,
  length(reduction_bucket_insert lane item buckets)=length buckets.
Proof.
  intros A lane;induction lane;intros item[|first rest];cbn;auto.
Qed.

Lemma reduction_bucket_insert_selected : forall A lane(item:A)buckets,
  lane<length buckets ->
  nth lane(reduction_bucket_insert lane item buckets)[]=item::nth lane buckets[].
Proof.
  intros A lane;induction lane;intros item[|first rest]Bound;cbn in *;try lia.
  - reflexivity.
  - apply IHlane;lia.
Qed.

Lemma reduction_bucket_insert_other : forall A selected other(item:A)buckets,
  other<>selected ->
  nth other(reduction_bucket_insert selected item buckets)[]=nth other buckets[].
Proof.
  intros A selected;induction selected;intros other item[|first rest]Different;
    destruct other;cbn in *;try reflexivity;try contradiction.
  apply IHselected;lia.
Qed.

Lemma concat_reduction_bucket_insert : forall A lane(item:A)buckets,
  lane<length buckets ->
  Permutation(concat(reduction_bucket_insert lane item buckets))(item::concat buckets).
Proof.
  intros A lane;induction lane;intros item[|first rest]Bound;cbn in *;try lia.
  - apply Permutation_refl.
  - eapply Permutation_trans.
    + apply Permutation_app_head;apply IHlane;lia.
    + apply Permutation_sym;apply Permutation_middle.
Qed.

Fixpoint reduction_bucket_partition {A:Type}(owner:A->nat)(lanes:nat)(items:list A) :=
  match items with
  | [] => repeat [] lanes
  | item::rest => reduction_bucket_insert(owner item)item(reduction_bucket_partition owner lanes rest)
  end.

Theorem reduction_bucket_partition_length : forall A owner lanes(items:list A),
  length(reduction_bucket_partition owner lanes items)=lanes.
Proof.
  intros A owner lanes items;induction items;cbn.
  - apply repeat_length.
  - rewrite reduction_bucket_insert_length;exact IHitems.
Qed.

Lemma concat_empty_reduction_buckets : forall A lanes,
  concat(repeat([]:list A)lanes)=[].
Proof. intros A lanes;induction lanes;cbn;auto. Qed.

Theorem reduction_bucket_partition_permutation : forall A owner lanes(items:list A),
  Forall(fun item=>owner item<lanes)items ->
  Permutation items(concat(reduction_bucket_partition owner lanes items)).
Proof.
  intros A owner lanes items;induction items as[|item rest IH];intros Owners;cbn.
  - rewrite concat_empty_reduction_buckets;apply Permutation_refl.
  - inversion Owners as[|head tail Owner Rest];subst.
    eapply Permutation_trans;[apply perm_skip;apply IH;exact Rest|].
    apply Permutation_sym;apply concat_reduction_bucket_insert.
    rewrite reduction_bucket_partition_length;exact Owner.
Qed.

Theorem reduction_bucket_partition_selected_filter : forall A owner lanes(items:list A)lane,
  lane<lanes ->Forall(fun item=>owner item<lanes)items ->
  nth lane(reduction_bucket_partition owner lanes items)[]=
    filter(fun item=>Nat.eqb(owner item)lane)items.
Proof.
  intros A owner lanes items;induction items as[|item rest IH];intros lane Lane Owners.
  - cbn;rewrite nth_repeat;reflexivity.
  - inversion Owners as[|head tail Owner Rest];subst;cbn.
    destruct(Nat.eqb(owner item)lane)eqn:Same.
    + apply Nat.eqb_eq in Same;rewrite Same,reduction_bucket_insert_selected.
      * rewrite IH by assumption;reflexivity.
      * rewrite reduction_bucket_partition_length;exact Lane.
    + rewrite reduction_bucket_insert_other.
      * apply IH;assumption.
      * apply Nat.eqb_neq in Same;lia.
Qed.

Definition strided_reduction_indices lanes count :=
  reduction_bucket_partition(fun index=>index mod lanes)lanes(seq 0 count).

Lemma strided_reduction_index_owners : forall lanes count,
  0<lanes ->Forall(fun index=>index mod lanes<lanes)(seq 0 count).
Proof.
  intros;apply Forall_forall;intros;apply Nat.mod_upper_bound;lia.
Qed.

Theorem strided_reduction_indices_complete : forall lanes count,
  0<lanes ->Permutation(seq 0 count)(concat(strided_reduction_indices lanes count)).
Proof.
  intros;apply reduction_bucket_partition_permutation;apply strided_reduction_index_owners;assumption.
Qed.

Theorem strided_reduction_indices_unique : forall lanes count,
  0<lanes ->NoDup(concat(strided_reduction_indices lanes count)).
Proof.
  intros; eapply Permutation_NoDup;[apply strided_reduction_indices_complete;exact H|apply seq_NoDup].
Qed.

Theorem strided_reduction_lane_filter : forall lanes count lane,
  0<lanes ->lane<lanes ->
  nth lane(strided_reduction_indices lanes count)[]=
    filter(fun index=>Nat.eqb(index mod lanes)lane)(seq 0 count).
Proof.
  intros;apply reduction_bucket_partition_selected_filter;[assumption|].
  apply strided_reduction_index_owners;assumption.
Qed.

Theorem strided_reduction_lane_index : forall lanes count lane index,
  0<lanes ->lane<lanes ->
  (In index(nth lane(strided_reduction_indices lanes count)[]) <->
    index<count /\index mod lanes=lane).
Proof.
  intros;rewrite strided_reduction_lane_filter by assumption.
  rewrite filter_In,in_seq,Nat.eqb_eq;lia.
Qed.

Lemma map_snd_indexed_reduction_terms : forall A start(items:list A),
  map snd(combine(seq start(length items))items)=items.
Proof. intros A start items;revert start;induction items;intros;cbn;[reflexivity|rewrite IHitems;reflexivity]. Qed.

Lemma map_concat_reduction_buckets : forall A B(f:A->B)buckets,
  map f(concat buckets)=concat(map(map f)buckets).
Proof. intros A B f buckets;induction buckets;cbn;[reflexivity|rewrite map_app,IHbuckets;reflexivity]. Qed.

Definition strided_reduction_terms {A:Type} lanes(items:list A) :=
  map(map snd)(reduction_bucket_partition
    (fun indexed:nat*A=>fst indexed mod lanes)lanes(combine(seq 0(length items))items)).

Theorem strided_reduction_terms_complete : forall A lanes(items:list A),
  0<lanes ->Permutation items(concat(strided_reduction_terms lanes items)).
Proof.
  intros A lanes items Positive;unfold strided_reduction_terms.
  rewrite <-map_concat_reduction_buckets.
  rewrite <-(map_snd_indexed_reduction_terms A 0 items)at 1.
  apply Permutation_map;apply reduction_bucket_partition_permutation.
  apply Forall_forall;intros indexed Member;apply Nat.mod_upper_bound;lia.
Qed.

Theorem strided_reduction_terms_count : forall A lanes(items:list A),
  0<lanes ->length(concat(strided_reduction_terms lanes items))=length items.
Proof. intros;apply Permutation_length;apply Permutation_sym;apply strided_reduction_terms_complete;assumption. Qed.

Theorem strided_reduction_terms_lane_count : forall A lanes(items:list A),
  length(strided_reduction_terms lanes items)=lanes.
Proof. intros;unfold strided_reduction_terms;rewrite length_map,reduction_bucket_partition_length;reflexivity. Qed.

Theorem strided_reduction_original_sum_norm : forall lanes terms,
  0<lanes ->
  reduction_terms_sum terms=reduction_terms_sum(concat(strided_reduction_terms lanes terms)) /\
  reduction_terms_norm terms=reduction_terms_norm(concat(strided_reduction_terms lanes terms)).
Proof. intros;apply reduction_terms_permutation;apply strided_reduction_terms_complete;assumption. Qed.

Theorem strided_reduction_lane_bounds : forall lanes terms lane,
  0<lanes ->lane<lanes ->
  (length(nth lane(strided_reduction_terms lanes terms)[])<=length terms)%nat /\
  (reduction_terms_norm(nth lane(strided_reduction_terms lanes terms)[])<=reduction_terms_norm terms)%Z.
Proof.
  intros lanes terms lane Positive Lane.
  assert(Member:In(nth lane(strided_reduction_terms lanes terms)[])(strided_reduction_terms lanes terms)).
  { apply nth_In;rewrite strided_reduction_terms_lane_count;exact Lane. }
  destruct(in_split _ _ Member)as[before[after Split]].
  pose proof(strided_reduction_terms_count _ lanes terms Positive)as Count.
  destruct(strided_reduction_original_sum_norm lanes terms Positive)as[Sum Norm].
  rewrite Split,concat_app in Count,Norm;cbn in Count,Norm.
  rewrite !length_app in Count;rewrite !reduction_terms_norm_append in Norm.
  pose proof(reduction_terms_norm_nonnegative(concat before)).
  pose proof(reduction_terms_norm_nonnegative(concat after)).
  split;lia.
Qed.
