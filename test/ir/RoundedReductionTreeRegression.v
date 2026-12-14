From Stdlib Require Import Lists.List Sorting.Permutation ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import AccumulationBudget.
From Kcert.Analyses Require Import base.RoundedReductionTree.
Import ListNotations.
Open Scope Z_scope.

Example tree_three_exact_terms :
  rounded_reduction_tree 16777216 0 [16777216;1;1]2 16777218.
Proof.
  change(rounded_reduction_tree 16777216 0([16777216]++([1]++[1]))(S(0+S(0+0)))16777218).
  apply RoundedTreeJoin with(left:=[16777216])(right:=[1;1])
    (left_count:=0%nat)(right_count:=1%nat)(left_value:=16777216)(right_value:=2).
  - exact(RoundedTreeLeaf 16777216 0 16777216).
  - change(rounded_reduction_tree 16777216 0([1]++[1])(S(0+0))2).
    apply(RoundedTreeJoin 16777216 0 [1][1]0 0 1 1 2).
    + exact(RoundedTreeLeaf 16777216 0 1).
    + exact(RoundedTreeLeaf 16777216 0 1).
    + change(0<=2);lia.
  - change(0<=16777218);lia.
Qed.

Example tree_lane_order_source_bound :
  (length[1%Z;16777216%Z;1%Z]=S 2)%nat /\
  Z.abs(16777218-reduction_terms_sum[1;16777216;1])<=
    accumulation_error_budget(length[1;16777216;1])2048 8388608(reduction_terms_norm[1;16777216;1]).
Proof.
  eapply fp32_reordered_tree_within_fp16_source_budget with(reordered:=[16777216;1;1]);
    [apply perm_swap|exact tree_three_exact_terms].
Qed.
