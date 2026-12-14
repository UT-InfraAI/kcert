(** Ordered statistics from the words held by the threads of a contiguous
    normalization group. The cache is indexed by worker, then source step. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.numerics Require Import PolicyOperations PolicyMoments.
Import ListNotations.
Local Open Scope nat_scope.

Definition rn_column workers worker step := step*workers+worker.
Definition rn_worker_columns workers steps worker :=
  map (rn_column workers worker) (seq 0 steps).
Definition rn_worker_words workers steps (load:nat->Z) worker :=
  map load (rn_worker_columns workers steps worker).
Definition rn_cache workers steps load :=
  map (rn_worker_words workers steps load) (seq 0 workers).
Definition rn_saved workers (cache:list (list Z)) column :=
  nth (column/workers) (nth (column mod workers) cache []) 0%Z.

Lemma rn_column_bounds : forall workers steps worker step,
  worker<workers -> step<steps -> rn_column workers worker step<steps*workers.
Proof. intros. unfold rn_column. nia. Qed.

Lemma rn_column_decode : forall workers worker step,
  worker<workers -> rn_column workers worker step mod workers=worker /\
    rn_column workers worker step/workers=step.
Proof.
  intros workers worker step Lane. unfold rn_column.
  split.
  - rewrite Nat.add_comm,Nat.Div0.mod_add. now apply Nat.mod_small.
  - rewrite Nat.div_add_l by lia. rewrite Nat.div_small by exact Lane. lia.
Qed.

Lemma rn_column_owned : forall workers steps column,
  0<workers -> column<steps*workers ->
  exists! owner:(nat*nat), let '(worker,step):=owner in
    worker<workers /\ step<steps /\ column=rn_column workers worker step.
Proof.
  intros workers steps col Positive Range.
  assert (Worker:col mod workers<workers) by (apply Nat.mod_upper_bound;lia).
  assert (Step:col/workers<steps) by (apply Nat.Div0.div_lt_upper_bound;nia).
  assert (Index:col=rn_column workers (col mod workers) (col/workers)) by
    (unfold rn_column;rewrite Nat.mul_comm;apply Nat.div_mod_eq).
  exists (col mod workers,col/workers). split;[now split;[|split]|].
  intros [worker step] [Worker' [_ Column]].
  destruct (rn_column_decode workers worker step Worker') as [A B]. now rewrite Column,A,B.
Qed.

Lemma rn_worker_word_at : forall workers steps load worker step,
  step<steps -> nth_error (rn_worker_words workers steps load worker) step=
    Some (load (rn_column workers worker step)).
Proof.
  intros workers steps load worker step Step. unfold rn_worker_words,rn_worker_columns.
  rewrite !nth_error_map. now rewrite nth_error_seq,(proj2 (Nat.ltb_lt _ _) Step).
Qed.

Lemma rn_cache_worker : forall workers steps load worker,
  worker<workers -> nth_error (rn_cache workers steps load) worker=Some (rn_worker_words workers steps load worker).
Proof.
  intros workers steps load worker Worker. unfold rn_cache. rewrite nth_error_map.
  now rewrite nth_error_seq,(proj2 (Nat.ltb_lt _ _) Worker).
Qed.

Lemma rn_saved_word : forall workers steps load column,
  0<workers -> column<steps*workers -> rn_saved workers (rn_cache workers steps load) column=load column.
Proof.
  intros workers steps load column Positive Range.
  assert (Worker:column mod workers<workers) by (apply Nat.mod_upper_bound;lia).
  assert (Step:column/workers<steps) by (apply Nat.Div0.div_lt_upper_bound;nia).
  unfold rn_saved.
  rewrite (@nth_error_nth _ _ _ _ [] (rn_cache_worker _ _ _ _ Worker)).
  rewrite (@nth_error_nth _ _ _ _ 0%Z (rn_worker_word_at _ _ _ _ _ Step)).
  f_equal. unfold rn_column. rewrite Nat.mul_comm. symmetry. apply Nat.div_mod_eq.
Qed.

Definition rn_group_index groups width row group column := (row*groups+group)*width+column.

Lemma rn_group_index_in_prefix : forall active groups width row group column,
  row<active -> group<groups -> column<width ->
  rn_group_index groups width row group column<active*groups*width.
Proof.
  intros active groups width row group column Row Group Column. unfold rn_group_index.
  change (rn_column width column (row*groups+group)<(active*groups)*width).
  apply rn_column_bounds;[exact Column|].
  change (rn_column groups group row<active*groups). now apply rn_column_bounds.
Qed.

Lemma rn_group_index_decode : forall groups width row group column,
  group<groups -> column<width ->
  let index:=rn_group_index groups width row group column in
  index mod width=column /\ index/width mod groups=group /\ index/width/groups=row.
Proof.
  intros groups width row group column Group Column index.
  destruct (rn_column_decode width column (row*groups+group) Column) as [Col Outer].
  destruct (rn_column_decode groups group row Group) as [GroupIndex Row].
  change (index mod width=column) in Col. change (index/width=row*groups+group) in Outer.
  split;[exact Col|]. now rewrite Outer.
Qed.

Lemma rn_group_index_unique : forall groups width row group column other_row other_group other_column,
  group<groups -> column<width -> other_group<groups -> other_column<width ->
  rn_group_index groups width row group column=rn_group_index groups width other_row other_group other_column ->
  row=other_row /\ group=other_group /\ column=other_column.
Proof.
  intros groups width row group column other_row other_group other_column Group Column OtherGroup OtherColumn Same.
  destruct (rn_group_index_decode groups width row group column Group Column) as [C [G R]].
  destruct (rn_group_index_decode groups width other_row other_group other_column OtherGroup OtherColumn) as [C' [G' R']].
  cbn zeta in *. rewrite Same in C,G,R. repeat split;congruence.
Qed.

Definition rn_ordered_add (words:list Z) := fold_left policy_add words 0%Z.
Definition rn_ordered_partials workers steps load :=
  map (fun worker=>rn_ordered_add (rn_worker_words workers steps load worker)) (seq 0 workers).
Definition rn_serial_total workers steps load := rn_ordered_add (rn_ordered_partials workers steps load).
Definition rn_cache_total cache := rn_ordered_add (map rn_ordered_add cache).
Definition rn_square word := policy_multiply word word.

Lemma rn_cache_total_is_staged : forall workers steps load,
  rn_cache_total (rn_cache workers steps load)=rn_serial_total workers steps load.
Proof. intros. unfold rn_cache_total,rn_cache,rn_serial_total,rn_ordered_partials. now rewrite map_map. Qed.

Lemma rn_cache_map : forall (op:Z->Z) workers steps load,
  map (map op) (rn_cache workers steps load)=rn_cache workers steps (fun column=>op (load column)).
Proof.
  intros. unfold rn_cache. rewrite map_map. apply map_ext. intros worker.
  unfold rn_worker_words. now rewrite map_map.
Qed.

(** The two staged reductions stay in the same FP32 order. The model for
    the retained pass computes the centered word only once. *)
Definition rn_retained_words count epsilon workers cache column :=
  let mean:=policy_divide (rn_cache_total cache) count in
  let centered:=map (map (fun word=>policy_subtract word mean)) cache in
  let variance:=policy_divide (rn_cache_total (map (map rn_square) centered)) count in
  let denominator:=policy_sqrt (policy_add variance epsilon) in
  policy_divide (rn_saved workers centered column) denominator.

Definition rn_staged_words count epsilon workers steps load column :=
  let mean:=policy_divide (rn_serial_total workers steps load) count in
  let variance:=policy_divide (rn_serial_total workers steps (fun i=>rn_square (policy_subtract (load i) mean))) count in
  let denominator:=policy_sqrt (policy_add variance epsilon) in
  policy_divide (policy_subtract (load column) mean) denominator.

Theorem rn_retained_words_match_staged : forall count epsilon workers steps load column,
  0<workers -> column<steps*workers ->
  rn_retained_words count epsilon workers (rn_cache workers steps load) column=
  rn_staged_words count epsilon workers steps load column.
Proof.
  intros. unfold rn_retained_words,rn_staged_words.
  rewrite rn_cache_total_is_staged. repeat rewrite rn_cache_map.
  rewrite rn_cache_total_is_staged,rn_saved_word by assumption.
  reflexivity.
Qed.

(** A short GroupNorm group uses the first source word as its shift. Reads
    from the retained values preserve the exact order of both moment folds. *)
Definition rn_shifted_group count epsilon (words:list Z) :=
  let first:=hd 0%Z words in
  let differences:=map (fun word=>policy_subtract word first) words in
  let t1:=rn_ordered_add differences in
  let t2:=rn_ordered_add (map rn_square differences) in
  (policy_add first (policy_divide t1 count),policy_moments_denom_word t1 t2 count epsilon).

Theorem rn_retained_shifted_group_matches_source : forall count epsilon workers steps load,
  0<workers ->
  rn_shifted_group count epsilon (map (rn_saved workers (rn_cache workers steps load)) (seq 0 (steps*workers)))=
  rn_shifted_group count epsilon (map load (seq 0 (steps*workers))).
Proof.
  intros count epsilon workers steps load Positive. f_equal.
  apply map_ext_in. intros column InRange. apply in_seq in InRange.
  apply rn_saved_word;lia.
Qed.

Definition rn_group_affine value (statistics:Z*Z) gain offset :=
  let '(mean,denominator):=statistics in
  policy_add (policy_multiply (policy_divide (policy_subtract value mean) denominator) gain) offset.

Theorem rn_retained_shifted_affine_matches_source : forall count epsilon workers steps load column gain offset,
  0<workers -> column<steps*workers ->
  let cached:=rn_saved workers (rn_cache workers steps load) in
  let columns:=seq 0 (steps*workers) in
  rn_group_affine (cached column) (rn_shifted_group count epsilon (map cached columns)) gain offset=
  rn_group_affine (load column) (rn_shifted_group count epsilon (map load columns)) gain offset.
Proof.
  intros count epsilon workers steps load column gain offset Positive Column.
  cbn zeta. rewrite rn_saved_word by assumption.
  now rewrite rn_retained_shifted_group_matches_source by assumption.
Qed.
