(** Layout and arithmetic of source-order training BatchNorm over the
    columns of a materialized row-major product. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Arith.Arith Lia ZArith.ZArith.
From Kcert.Analyses.ordered_gemm Require Import RowNormRetention.
From Kcert.Spec.numerics Require Import PolicyOperations PolicyMoments.
Import ListNotations.
Local Open Scope nat_scope.

Definition cbn_source_index columns leaf_rows leaf row column :=
  (leaf*leaf_rows+row)*columns+column.
Definition cbn_native_index columns vector_words leaf_rows leaf row vector component :=
  (leaf*leaf_rows+row)*columns+(vector*vector_words+component).

Theorem cbn_native_read_matches_source : forall columns leaf_rows leaves vector_words
  leaf row vector component,
  (leaf<leaves)%nat -> (row<leaf_rows)%nat -> (component<vector_words)%nat ->
  (vector*vector_words+component<columns)%nat ->
  cbn_native_index columns vector_words leaf_rows leaf row vector component=
    cbn_source_index columns leaf_rows leaf row (vector*vector_words+component) /\
  (cbn_native_index columns vector_words leaf_rows leaf row vector component<
    leaves*leaf_rows*columns)%nat.
Proof.
  intros. split;[reflexivity|].
  unfold cbn_native_index. apply rn_column_bounds;[assumption|].
  unfold rn_column. apply rn_column_bounds;assumption.
Qed.

Theorem cbn_vector_publication_exactly_once : forall width vectors index,
  0<width -> index<vectors*width ->
  exists! owner : nat*nat, let '(vector,component):=owner in
    vector<vectors /\ component<width /\ index=vector*width+component.
Proof.
  intros width vectors index Positive Index.
  destruct (rn_column_owned width vectors index Positive Index) as [[component vector] [Own Unique]].
  destruct Own as [Component [Vector Eq]]. exists (vector,component).
  split;[auto|].
  intros [other_vector other_component] [Vector' [Component' Eq']].
  specialize (Unique (other_component,other_vector)).
  assert (Equal:(component,vector)=(other_component,other_vector)).
  { apply Unique. repeat split;assumption. }
  inversion Equal. reflexivity.
Qed.

Definition cbn_input (value bias:Z) (scale:option Z) :=
  let linear:=policy_add value bias in
  match scale with Some gain=>policy_multiply linear gain | None=>linear end.
Definition cbn_leaf leaf_rows (read:nat->Z) leaf :=
  rn_ordered_add (map (fun row=>read (leaf*leaf_rows+row)) (seq 0 leaf_rows)).
Definition cbn_ordered_sum leaves leaf_rows read :=
  rn_ordered_add (map (cbn_leaf leaf_rows read) (seq 0 leaves)).
Definition cbn_source_mean leaves leaf_rows count read :=
  policy_divide (cbn_ordered_sum leaves leaf_rows read) count.
Definition cbn_source_variance leaves leaf_rows count mean read :=
  policy_divide (cbn_ordered_sum leaves leaf_rows
    (fun row=>rn_square (policy_subtract (read row) mean))) count.
Definition cbn_denominator variance epsilon := policy_sqrt (policy_add variance epsilon).
Definition cbn_running_update old batch keep take :=
  policy_add (policy_multiply old keep) (policy_multiply batch take).
Definition cbn_running_variance old variance count degrees keep take :=
  cbn_running_update old (policy_divide (policy_multiply variance count) degrees) keep take.
Definition cbn_affine input mean radius gamma beta :=
  rn_group_affine input (mean,radius) gamma beta.

Definition cbn_vector_leaf columns vector_words leaf_rows
  (load:nat->Z) (pre:nat->Z->Z) leaf vector component :=
  rn_ordered_add (map (fun row=>
    pre (vector*vector_words+component) (load
      (cbn_native_index columns vector_words leaf_rows leaf row vector component)))
    (seq 0 leaf_rows)).

Theorem cbn_vector_leaf_preserves_rounding : forall columns vector_words leaf_rows load pre leaf vector component,
  let column:=vector*vector_words+component in
  cbn_vector_leaf columns vector_words leaf_rows load pre leaf vector component=
  cbn_leaf leaf_rows (fun row=>pre column (load (row*columns+column))) leaf.
Proof. reflexivity. Qed.

Definition cbn_advance_counter (counter:Z) := Z.modulo (counter+1) (2^64).
Lemma cbn_advance_counter_no_wrap : forall counter,
  (0<=counter<2^64-1)%Z -> cbn_advance_counter counter=(counter+1)%Z.
Proof. intros. unfold cbn_advance_counter. apply Z.mod_small. lia. Qed.

(** The optimized leaves publish the same per-column words as the source
    before either subsequent pass reads them. *)
Definition cbn_vector_sum columns vector_words leaves leaf_rows load pre vector component :=
  rn_ordered_add (map (fun leaf=>cbn_vector_leaf columns vector_words leaf_rows load pre leaf vector component)
    (seq 0 leaves)).

Lemma cbn_vector_sum_preserves_rounding : forall columns vector_words leaves leaf_rows load pre vector component,
  let column:=vector*vector_words+component in
  cbn_vector_sum columns vector_words leaves leaf_rows load pre vector component=
  cbn_ordered_sum leaves leaf_rows (fun row=>pre column (load (row*columns+column))).
Proof. reflexivity. Qed.

Record cbn_channel_words := {
  cbn_column_mean_word : Z;
  cbn_column_variance_word : Z;
  cbn_column_radius_word : Z;
  cbn_column_updated_mean_word : Z;
  cbn_column_updated_var_word : Z
}.

Definition cbn_finish_column variance mean epsilon count degrees keep take old_mean old_var :=
  {|cbn_column_mean_word:=mean;
    cbn_column_variance_word:=variance;
    cbn_column_radius_word:=cbn_denominator variance epsilon;
    cbn_column_updated_mean_word:=cbn_running_update old_mean mean keep take;
    cbn_column_updated_var_word:=cbn_running_variance old_var variance count degrees keep take|}.

Definition cbn_source_column leaves leaf_rows count degrees epsilon keep take
  (read:nat->Z) old_mean old_var :=
  let mean:=cbn_source_mean leaves leaf_rows count read in
  let variance:=cbn_source_variance leaves leaf_rows count mean read in
  cbn_finish_column variance mean epsilon count degrees keep take old_mean old_var.

Definition cbn_vector_column columns vector_words leaves leaf_rows count degrees epsilon keep take
  load pre vector component old_mean old_var :=
  let mean:=policy_divide (cbn_vector_sum columns vector_words leaves leaf_rows load pre vector component) count in
  let centered column word := rn_square (policy_subtract (pre column word) mean) in
  let variance:=policy_divide (cbn_vector_sum columns vector_words leaves leaf_rows load centered vector component) count in
  cbn_finish_column variance mean epsilon count degrees keep take old_mean old_var.

Theorem cbn_column_publication_matches_source : forall columns vector_words leaves leaf_rows count degrees
  epsilon keep take load pre vector component old_mean old_var,
  let column:=vector*vector_words+component in
  cbn_vector_column columns vector_words leaves leaf_rows count degrees epsilon keep take
    load pre vector component old_mean old_var=
  cbn_source_column leaves leaf_rows count degrees epsilon keep take
    (fun row=>pre column (load (row*columns+column))) old_mean old_var.
Proof. reflexivity. Qed.

Definition cbn_output_word (post:Z->Z) input gamma beta stats :=
  post (cbn_affine input (cbn_column_mean_word stats) (cbn_column_radius_word stats) gamma beta).

Theorem cbn_column_apply_matches_source : forall columns vector_words leaves leaf_rows count degrees epsilon keep take
  load pre vector component old_mean old_var post row gamma beta,
  let column:=vector*vector_words+component in
  let read:=fun row=>pre column (load (row*columns+column)) in
  cbn_output_word post (read row) gamma beta
    (cbn_vector_column columns vector_words leaves leaf_rows count degrees epsilon keep take
       load pre vector component old_mean old_var)=
  cbn_output_word post (read row) gamma beta
    (cbn_source_column leaves leaf_rows count degrees epsilon keep take read old_mean old_var).
Proof. reflexivity. Qed.

Record cbn_running_state := {
  cbn_running_mean_words : nat->Z;
  cbn_running_variance_words : nat->Z;
  cbn_batch_counter_word : Z
}.

Definition cbn_carry_state (observed:option (nat->cbn_channel_words)) prior :=
  {|cbn_running_mean_words:=match observed with
      | Some next=>fun column=>cbn_column_updated_mean_word (next column)
      | None=>cbn_running_mean_words prior end;
    cbn_running_variance_words:=match observed with
      | Some next=>fun column=>cbn_column_updated_var_word (next column)
      | None=>cbn_running_variance_words prior end;
    cbn_batch_counter_word:=cbn_advance_counter (cbn_batch_counter_word prior)|}.

Theorem cbn_empty_carry prior :
  cbn_running_mean_words (cbn_carry_state None prior)=cbn_running_mean_words prior /\
  cbn_running_variance_words (cbn_carry_state None prior)=cbn_running_variance_words prior /\
  cbn_batch_counter_word (cbn_carry_state None prior)=cbn_advance_counter (cbn_batch_counter_word prior).
Proof. repeat split;reflexivity. Qed.

Lemma cbn_carry_same_publication : forall first second prior,
  (forall column,first column=second column) ->
  forall column,
  cbn_running_mean_words (cbn_carry_state (Some first) prior) column=
    cbn_running_mean_words (cbn_carry_state (Some second) prior) column /\
  cbn_running_variance_words (cbn_carry_state (Some first) prior) column=
    cbn_running_variance_words (cbn_carry_state (Some second) prior) column.
Proof. intros first second prior Same column;cbn;now rewrite Same. Qed.
