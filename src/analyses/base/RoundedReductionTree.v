(** * Schedule-independent integer bounds for finite rounded reduction trees.
    Actual floating operations must separately establish every local rounding
    inequality. This abstract trace introduces no arithmetic axiom. *)
From Stdlib Require Import Lists.List Sorting.Permutation ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import AccumulationBudget.
Import ListNotations.
Open Scope Z_scope.

Lemma tree_budget_norm_monotone : forall steps denominator noise first second,
  0<denominator -> first<=second ->
  accumulation_error_budget steps denominator noise first<=
    accumulation_error_budget steps denominator noise second.
Proof.
  induction steps;intros denominator noise first second Denominator Norm;cbn;[lia|].
  specialize(IHsteps denominator noise first second Denominator Norm).
  pose proof(budget_ceil_mono
    (first+accumulation_error_budget steps denominator noise first)
    (second+accumulation_error_budget steps denominator noise second)
    denominator ltac:(lia) Denominator);lia.
Qed.

Lemma tree_budget_chunks : forall first second denominator noise norm,
  accumulation_error_budget (first+second) denominator noise norm=
    accumulation_error_budget first denominator noise norm+
    accumulation_error_budget second denominator noise
      (norm+accumulation_error_budget first denominator noise norm).
Proof.
  intros first second;induction second;intros denominator noise norm.
  - rewrite Nat.add_0_r;cbn;lia.
  - rewrite Nat.add_succ_r;cbn[accumulation_error_budget];rewrite IHsecond.
    replace(norm+(accumulation_error_budget first denominator noise norm+
      accumulation_error_budget second denominator noise
        (norm+accumulation_error_budget first denominator noise norm)))with
      ((norm+accumulation_error_budget first denominator noise norm)+
        accumulation_error_budget second denominator noise
          (norm+accumulation_error_budget first denominator noise norm))by ring.
    ring.
Qed.

Theorem tree_budget_children : forall first second denominator noise left_norm right_norm,
  0<denominator ->0<=noise ->0<=left_norm ->0<=right_norm ->
  accumulation_error_budget first denominator noise left_norm+
    accumulation_error_budget second denominator noise right_norm<=
    accumulation_error_budget (first+second) denominator noise(left_norm+right_norm).
Proof.
  intros first second denominator noise left_norm right_norm Denominator Noise Left Right.
  rewrite tree_budget_chunks.
  pose proof(tree_budget_norm_monotone first denominator noise left_norm(left_norm+right_norm)Denominator ltac:(lia)).
  pose proof(accumulation_error_nonnegative first denominator noise(left_norm+right_norm)Denominator Noise ltac:(lia)).
  pose proof(tree_budget_norm_monotone second denominator noise right_norm
    (left_norm+right_norm+accumulation_error_budget first denominator noise(left_norm+right_norm))Denominator ltac:(lia));lia.
Qed.

Fixpoint reduction_terms_sum(terms:list Z):Z:=match terms with []=>0|term::rest=>term+reduction_terms_sum rest end.
Fixpoint reduction_terms_norm(terms:list Z):Z:=match terms with []=>0|term::rest=>Z.abs term+reduction_terms_norm rest end.
Lemma reduction_terms_sum_append : forall left right,
  reduction_terms_sum(left++right)=reduction_terms_sum left+reduction_terms_sum right.
Proof. induction left;intros;cbn;[lia|rewrite IHleft;lia]. Qed.
Lemma reduction_terms_norm_append : forall left right,
  reduction_terms_norm(left++right)=reduction_terms_norm left+reduction_terms_norm right.
Proof. induction left;intros;cbn;[lia|rewrite IHleft;lia]. Qed.
Lemma reduction_terms_norm_nonnegative : forall terms,0<=reduction_terms_norm terms.
Proof. induction terms;cbn;[lia|pose proof(Z.abs_nonneg a);lia]. Qed.
Lemma reduction_terms_sum_bounded : forall terms,
  Z.abs(reduction_terms_sum terms)<=reduction_terms_norm terms.
Proof. induction terms;cbn;[lia|pose proof(Z.abs_triangle a(reduction_terms_sum terms));lia]. Qed.

Inductive rounded_reduction_tree denominator noise : list Z -> nat -> Z -> Prop :=
| RoundedTreeLeaf : forall term,
    rounded_reduction_tree denominator noise[term]0 term
| RoundedTreeJoin : forall left right left_count right_count left_value right_value value,
    rounded_reduction_tree denominator noise left left_count left_value ->
    rounded_reduction_tree denominator noise right right_count right_value ->
    denominator*Z.abs(value-(left_value+right_value))<=
      Z.abs(left_value+right_value)+denominator*noise ->
    rounded_reduction_tree denominator noise(left++right)(S(left_count+right_count))value.

Theorem rounded_tree_leaf_and_join_count : forall denominator noise terms count value,
  rounded_reduction_tree denominator noise terms count value ->
  (length terms=S count)%nat.
Proof.
  intros denominator noise terms count value Trace;induction Trace;cbn;[reflexivity|].
  rewrite length_app,IHTrace1,IHTrace2;lia.
Qed.

Theorem rounded_tree_error : forall denominator noise terms count value,
  0<denominator ->0<=noise ->
  rounded_reduction_tree denominator noise terms count value ->
  Z.abs(value-reduction_terms_sum terms)<=
    accumulation_error_budget count denominator noise(reduction_terms_norm terms).
Proof.
  intros denominator noise terms count value Denominator Noise Trace.
  induction Trace as[term|left right lc rc lv rv value Left IHLeft Right IHRight Local].
  - cbn;rewrite Z.add_0_r,Z.sub_diag;cbn;lia.
  - rewrite reduction_terms_sum_append,reduction_terms_norm_append.
    set(norm:=reduction_terms_norm left+reduction_terms_norm right).
    set(previous:=accumulation_error_budget(lc+rc)denominator noise norm).
    assert(Children:Z.abs((lv+rv)-(reduction_terms_sum left+reduction_terms_sum right))<=previous).
    { pose proof(tree_budget_children lc rc denominator noise(reduction_terms_norm left)(reduction_terms_norm right)
        Denominator Noise(reduction_terms_norm_nonnegative left)(reduction_terms_norm_nonnegative right)).
      replace((lv+rv)-(reduction_terms_sum left+reduction_terms_sum right))with
        ((lv-reduction_terms_sum left)+(rv-reduction_terms_sum right))by ring.
      pose proof(Z.abs_triangle(lv-reduction_terms_sum left)(rv-reduction_terms_sum right));unfold previous,norm;lia. }
    assert(Magnitude:Z.abs(lv+rv)<=norm+previous).
    { pose proof(reduction_terms_sum_bounded(left++right))as Ideal.
      rewrite reduction_terms_sum_append,reduction_terms_norm_append in Ideal.
      replace(lv+rv)with(((lv+rv)-(reduction_terms_sum left+reduction_terms_sum right))+
        (reduction_terms_sum left+reduction_terms_sum right))by ring.
      pose proof(Z.abs_triangle((lv+rv)-(reduction_terms_sum left+reduction_terms_sum right))
        (reduction_terms_sum left+reduction_terms_sum right));unfold norm in *;lia. }
    assert(Rounding:Z.abs(value-(lv+rv))<=budget_ceil(norm+previous)denominator+noise).
    { pose proof(budget_ceil_upper(norm+previous)denominator Denominator);nia. }
    cbn[accumulation_error_budget];fold norm previous.
    replace(value-(reduction_terms_sum left+reduction_terms_sum right))with
      ((value-(lv+rv))+((lv+rv)-(reduction_terms_sum left+reduction_terms_sum right)))by ring.
    pose proof(Z.abs_triangle(value-(lv+rv))((lv+rv)-(reduction_terms_sum left+reduction_terms_sum right)));lia.
Qed.


Lemma tree_budget_ceil_denominator_monotone : forall norm small large,
  0<=norm ->0<small ->small<=large ->
  budget_ceil norm large<=budget_ceil norm small.
Proof.
  intros norm small large Norm Small Order.
  pose proof(budget_ceil_upper norm small Small)as Upper.
  pose proof(budget_ceil_nonnegative norm small Norm Small)as Nonnegative.
  pose proof(Z.div_mod(norm+large-1)large ltac:(lia))as Quotient.
  pose proof(Z.mod_pos_bound(norm+large-1)large ltac:(lia))as Remainder.
  unfold budget_ceil in *;nia.
Qed.

Theorem tree_budget_precision_monotone : forall steps fast_denominator slow_denominator fast_noise slow_noise norm,
  0<=norm ->0<slow_denominator ->slow_denominator<=fast_denominator ->
  0<=fast_noise ->fast_noise<=slow_noise ->
  accumulation_error_budget steps fast_denominator fast_noise norm<=
    accumulation_error_budget steps slow_denominator slow_noise norm.
Proof.
  induction steps;intros fast_denominator slow_denominator fast_noise slow_noise norm Norm Denominator Precision Noise NoiseOrder;
    cbn[accumulation_error_budget];[lia|].
  specialize(IHsteps fast_denominator slow_denominator fast_noise slow_noise norm Norm Denominator Precision Noise NoiseOrder).
  pose proof(accumulation_error_nonnegative steps fast_denominator fast_noise norm ltac:(lia) Noise Norm).
  pose proof(budget_ceil_mono(norm+accumulation_error_budget steps fast_denominator fast_noise norm)
    (norm+accumulation_error_budget steps slow_denominator slow_noise norm)fast_denominator ltac:(lia) ltac:(lia)).
  pose proof(tree_budget_ceil_denominator_monotone(norm+accumulation_error_budget steps slow_denominator slow_noise norm)
    slow_denominator fast_denominator ltac:(lia) Denominator Precision);lia.
Qed.

Theorem fp32_tree_within_fp16_accumulation_budget : forall terms count value,
  rounded_reduction_tree 16777216 0 terms count value ->
  Z.abs(value-reduction_terms_sum terms)<=
    accumulation_error_budget count 2048 8388608(reduction_terms_norm terms).
Proof.
  intros terms count value Trace.
  pose proof(rounded_tree_error 16777216 0 terms count value ltac:(lia) ltac:(lia)Trace).
  pose proof(tree_budget_precision_monotone count 16777216 2048 0 8388608(reduction_terms_norm terms)
    (reduction_terms_norm_nonnegative terms)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia));lia.
Qed.


Lemma tree_budget_count_monotone : forall first second denominator noise norm,
  (first<=second)%nat ->0<denominator ->0<=noise ->0<=norm ->
  accumulation_error_budget first denominator noise norm<=
    accumulation_error_budget second denominator noise norm.
Proof.
  intros first second denominator noise norm Count Denominator Noise Norm.
  induction Count;[lia|].
  cbn[accumulation_error_budget].
  pose proof(accumulation_error_nonnegative m denominator noise norm Denominator Noise Norm).
  pose proof(budget_ceil_nonnegative(norm+accumulation_error_budget m denominator noise norm)denominator ltac:(lia)Denominator);lia.
Qed.

Lemma reduction_terms_permutation : forall original reordered,
  Permutation original reordered ->
  reduction_terms_sum original=reduction_terms_sum reordered /\
    reduction_terms_norm original=reduction_terms_norm reordered.
Proof.
  intros original reordered Order;induction Order;cbn.
  - auto.
  - destruct IHOrder;split;lia.
  - split;lia.
  - destruct IHOrder1,IHOrder2;split;lia.
Qed.

Theorem fp32_reordered_tree_within_fp16_source_budget : forall original reordered count value,
  Permutation original reordered ->
  rounded_reduction_tree 16777216 0 reordered count value ->
  (length original=S count)%nat /\
  Z.abs(value-reduction_terms_sum original)<=
    accumulation_error_budget(length original)2048 8388608(reduction_terms_norm original).
Proof.
  intros original reordered count value Order Trace.
  destruct(reduction_terms_permutation original reordered Order)as[Sum Norm].
  pose proof(rounded_tree_leaf_and_join_count 16777216 0 reordered count value Trace)as Count.
  pose proof(Permutation_length Order)as Length.
  split;[lia|].
  rewrite Sum,Norm.
  pose proof(fp32_tree_within_fp16_accumulation_budget reordered count value Trace).
  pose proof(tree_budget_count_monotone count(length original)2048 8388608(reduction_terms_norm reordered)
    ltac:(lia)ltac:(lia)ltac:(lia)(reduction_terms_norm_nonnegative reordered));lia.
Qed.
