(** The registered two-pass source's contiguous chunk sums are ordinary word trees. *)
From Stdlib Require Import Lists.List Reals.Reals ZArith.ZArith Arith.PeanoNat Lia Lra Psatz.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding PolicyOperations PolicySums PolicyBracket.
From Kcert.Analyses.numerics Require Import ColumnBatchNormShiftedTree.
From Kcert.Analyses.ordered_gemm Require Import ColumnBatchNormOrder RowNormRetention.
Import ListNotations.
Local Open Scope R_scope.

Definition cbh_ordered_leaf leaf_rows (sample:nat->Z) leaf :=
  cbh_serial (map (fun offset=>CbhWord (sample (leaf*leaf_rows+offset)%nat)) (seq 0 leaf_rows)).

Definition cbh_ordered_tree leaves leaf_rows sample :=
  cbh_serial (map (cbh_ordered_leaf leaf_rows sample) (seq 0 leaves)).

Lemma cbh_fold_eval : forall leaves seed,
  cbh_eval (fold_left CbhJoin leaves seed)=fold_left policy_add (map cbh_eval leaves) (cbh_eval seed).
Proof. induction leaves;intros seed;[reflexivity|cbn;apply IHleaves]. Qed.

Theorem cbh_ordered_tree_matches_source : forall leaves leaf_rows sample,
  cbh_eval (cbh_ordered_tree leaves leaf_rows sample)=cbn_ordered_sum leaves leaf_rows sample.
Proof.
  intros leaves leaf_rows sample.
  unfold cbh_ordered_tree,cbh_serial,cbn_ordered_sum,rn_ordered_add at 1.
  rewrite cbh_fold_eval,map_map. cbn [cbh_eval].
  unfold rn_ordered_add. f_equal. apply map_ext. intros leaf.
  unfold cbh_ordered_leaf,cbh_serial,cbn_leaf,rn_ordered_add.
  rewrite cbh_fold_eval,map_map. reflexivity.
Qed.

Lemma cbh_ordered_leaf_depth : forall leaf_rows sample leaf,
  (cbh_depth (cbh_ordered_leaf leaf_rows sample leaf)<=leaf_rows)%nat.
Proof.
  intros leaf_rows sample leaf. unfold cbh_ordered_leaf,cbh_serial.
  set (trees:=map (fun offset=>CbhWord (sample (leaf*leaf_rows+offset)%nat)) (seq 0 leaf_rows)).
  assert (Length:length trees=leaf_rows) by (unfold trees;now rewrite length_map,length_seq).
  rewrite <-Length. change (cbh_depth (fold_left CbhJoin trees CbhZero)<=0+length trees)%nat.
  apply cbh_fold_depth;[|reflexivity].
  intros leaf_tree Member. unfold trees in Member. apply in_map_iff in Member as [? [<- _]]. reflexivity.
Qed.

Theorem cbh_ordered_tree_depth : forall leaves leaf_rows sample,
  (cbh_depth (cbh_ordered_tree leaves leaf_rows sample)<=leaf_rows+leaves)%nat.
Proof.
  intros leaves leaf_rows sample. unfold cbh_ordered_tree,cbh_serial.
  replace (leaf_rows+leaves)%nat with
    (leaf_rows+length (map (cbh_ordered_leaf leaf_rows sample) (seq 0 leaves)))%nat
    by (rewrite length_map,length_seq;reflexivity).
  apply cbh_fold_depth; [|cbn;lia].
  intros tile Member. apply in_map_iff in Member as [leaf [<- _]]. apply cbh_ordered_leaf_depth.
Qed.

Theorem cbh_ordered_tree_terms : forall leaves leaf_rows sample,
  cbh_terms (cbh_ordered_tree leaves leaf_rows sample)=map sample (seq 0 (leaves*leaf_rows)).
Proof.
  intros leaves leaf_rows sample. unfold cbh_ordered_tree,cbh_serial.
  rewrite cbh_fold_terms. cbn [cbh_terms app].
  rewrite cbh_flat_map_map,<-cbh_contiguous_tiles. apply flat_map_ext. intros leaf.
  unfold cbh_ordered_leaf,cbh_serial. rewrite cbh_fold_terms. cbn [cbh_terms app].
  rewrite cbh_flat_map_words. reflexivity.
Qed.

Theorem cbh_ordered_source_roundoff : forall leaves leaf_rows sample,
  let count := (leaves*leaf_rows)%nat in
  let norm := policy_sum count (fun row=>Rabs (fp32_word_real (sample row))) in
  (forall row,(row<count)%nat -> policy_finite (sample row)) ->
  (1+fp32_u)^(leaf_rows+leaves)*norm<=policy_overflow ->
  policy_finite (cbn_ordered_sum leaves leaf_rows sample) /\
  Rabs (fp32_word_real (cbn_ordered_sum leaves leaf_rows sample)-
    policy_sum count (fun row=>fp32_word_real (sample row)))<=((1+fp32_u)^(leaf_rows+leaves)-1)*norm.
Proof.
  intros leaves leaf_rows sample count norm Domain Room.
  set (tree:=cbh_ordered_tree leaves leaf_rows sample).
  pose proof (cbh_ordered_tree_terms leaves leaf_rows sample) as Terms.
  change (cbh_terms tree=map sample (seq 0 count)) in Terms.
  destruct (cbh_tree_term_properties tree) as [Ideal [Norm Finite]].
  rewrite Terms,cbh_real_indexed_sum in Ideal,Norm. fold norm in Norm.
  assert (Nonnegative:0<=norm) by (rewrite <-Norm;apply cbh_norm_nonnegative).
  assert (TreeFinite:cbh_finite tree).
  { apply Finite. rewrite Terms. apply Forall_forall. intros term Present.
    apply in_map_iff in Present as [row [<- Row]]. apply Domain. apply in_seq in Row. lia. }
  assert (Growth:(1+fp32_u)^cbh_depth tree<=(1+fp32_u)^(leaf_rows+leaves)).
  { pose proof policy_u_range. apply policy_pow_monotone;[lra|apply cbh_ordered_tree_depth]. }
  destruct (cbh_tree_roundoff tree TreeFinite ltac:(rewrite Norm;nra)) as [Good Bound].
  rewrite Ideal,Norm in Bound.
  unfold tree in Bound. rewrite cbh_ordered_tree_matches_source in Bound.
  unfold tree in Good.
  rewrite cbh_ordered_tree_matches_source in Good. split;[exact Good|].
  eapply Rle_trans;[exact Bound|].
  apply Rmult_le_compat_r;[exact Nonnegative|]. fold tree. lra.
Qed.

From Kcert.Spec.numerics Require Import PolicyTransport PolicyNormalization PolicyMoments.

Theorem cbh_ordered_source_mean_budget : forall leaves leaf_rows sample count_word,
  let n := (leaves*leaf_rows)%nat in
  let total := cbn_ordered_sum leaves leaf_rows sample in
  let norm := policy_sum n (fun row=>Rabs (fp32_word_real (sample row))) in
  let room := (1+fp32_u)^(leaf_rows+leaves) in
  (0<n)%nat -> policy_finite count_word -> fp32_word_real count_word=INR n ->
  (forall row,(row<n)%nat -> policy_finite (sample row)) -> room*norm<=policy_overflow ->
  Rabs (fp32_word_real total/fp32_word_real count_word)<=policy_overflow ->
  policy_finite (cbn_source_mean leaves leaf_rows count_word sample) /\
  Rabs (fp32_word_real (cbn_source_mean leaves leaf_rows count_word sample)-
        policy_mean n (fun row=>fp32_word_real (sample row))) <=
    (room-1)*norm/INR n+fp32_u*Rabs (fp32_word_real total/INR n)+policy_tiny.
Proof.
  intros leaves leaf_rows sample count_word n total norm room Positive Count CountValue Words SumRoom DivideRoom.
  pose proof (policy_group_count n Positive) as CountPositive.
  destruct (cbh_ordered_source_roundoff leaves leaf_rows sample Words SumRoom) as [Total SumError].
  destruct (policy_divide_error total count_word Total Count ltac:(rewrite CountValue;lra) DivideRoom)
    as [Mean [_ DivideError]].
  split;[exact Mean|].
  fold total room norm in SumError. rewrite CountValue in DivideError.
  set (ideal:=policy_sum n (fun row=>fp32_word_real (sample row))).
  assert (Scaled:Rabs (fp32_word_real total/INR n-ideal/INR n)<=(room-1)*norm/INR n).
  { replace (fp32_word_real total/INR n-ideal/INR n) with
      ((fp32_word_real total-ideal)*/INR n) by (field;lra).
    rewrite Rabs_mult,(Rabs_pos_eq (/INR n)) by (left;apply Rinv_0_lt_compat;lra).
    apply Rmult_le_compat_r;[left;apply Rinv_0_lt_compat;lra|exact SumError]. }
  change (Rabs (fp32_word_real (policy_divide total count_word)-ideal/INR n)<=
    (room-1)*norm/INR n+fp32_u*Rabs (fp32_word_real total/INR n)+policy_tiny).
  pose proof (policy_abs_sub_triangle (fp32_word_real (policy_divide total count_word))
    (fp32_word_real total/INR n) (ideal/INR n)). lra.
Qed.

Theorem cbh_ordered_source_variance_budget : forall leaves leaf_rows sample count_word mean mean_error,
  let n := (leaves*leaf_rows)%nat in
  let terms := policy_moment_square sample mean in
  let total := cbn_ordered_sum leaves leaf_rows terms in
  let norm := policy_sum n (fun row=>Rabs (fp32_word_real (terms row))) in
  let error := ((1+fp32_u)^(leaf_rows+leaves)-1)*norm in
  let ideal := fun row=>fp32_word_real (sample row) in
  let center_sum := policy_sum n (fun row=>policy_shifted sample mean row*policy_shifted sample mean row) in
  (0<n)%nat -> policy_finite mean -> policy_finite count_word -> fp32_word_real count_word=INR n ->
  Rabs (fp32_word_real mean-policy_mean n ideal)<=mean_error ->
  (forall row,(row<n)%nat -> policy_finite (sample row) /\
    Rabs (policy_shifted sample mean row)<=policy_overflow /\
    Rabs (fp32_word_real (policy_moment_term sample mean row)*
      fp32_word_real (policy_moment_term sample mean row))<=policy_overflow) ->
  (1+fp32_u)^(leaf_rows+leaves)*norm<=policy_overflow ->
  Rabs (fp32_word_real total/fp32_word_real count_word)<=policy_overflow ->
  policy_finite (cbn_source_variance leaves leaf_rows count_word mean sample) /\
  Rabs (fp32_word_real (cbn_source_variance leaves leaf_rows count_word mean sample)-policy_variance n ideal)<=
    policy_second_error n error center_sum (fp32_word_real total)+mean_error*mean_error.
Proof.
  intros leaves leaf_rows sample count_word mean mean_error n terms total norm error ideal center_sum
    Positive Mean Count CountValue MeanError Words SumRoom DivideRoom.
  assert (Terms:forall row,(row<n)%nat -> policy_finite (terms row)).
  { intros row Row. destruct (Words row Row) as [W [Difference Square]].
    exact (proj1 (policy_moment_square_error sample mean row W Mean Difference Square)). }
  destruct (cbh_ordered_source_roundoff leaves leaf_rows terms Terms SumRoom) as [Total SumError].
  destruct (policy_moments_second n sample mean total count_word error Positive Mean Total Count
    CountValue Words SumError DivideRoom) as [Var SecondError].
  split;[exact Var|].
  fold center_sum in SecondError.
  pose proof (policy_shifted_variance n sample mean Positive) as Identity.
  pose proof (policy_shifted_sum n sample mean Positive) as Shift.
  fold center_sum ideal in Identity. fold ideal in Shift.
  set (s:=policy_sum n (policy_shifted sample mean)/INR n) in *.
  assert (MeanBound:Rabs s<=mean_error).
  { rewrite Shift. replace (policy_mean n ideal-fp32_word_real mean)
      with (-(fp32_word_real mean-policy_mean n ideal)) by ring.
    now rewrite Rabs_Ropp. }
  assert (MeanSquare:s*s<=mean_error*mean_error).
  { replace (s*s) with (Rabs s*Rabs s).
    - apply Rmult_le_compat;try apply Rabs_pos;exact MeanBound.
    - rewrite <-Rabs_mult,Rabs_pos_eq by nra;reflexivity. }
  set (v:=fp32_word_real (policy_divide total count_word)) in *.
  change (Rabs (v-policy_variance n ideal)<=policy_second_error n error center_sum (fp32_word_real total)+mean_error*mean_error).
  pose proof (policy_abs_sub_triangle v (center_sum/INR n) (policy_variance n ideal)) as Combined.
  replace (center_sum/INR n-policy_variance n ideal) with (s*s) in Combined by lra.
  rewrite (Rabs_pos_eq (s*s)) in Combined by nra. lra.
Qed.
