(** * Exact index lists for a fuelled positive-stride reduction loop. *)
From Stdlib Require Import Lists.List Sorting.Sorted Arith.PeanoNat Lia.
From Kcert.Analyses Require Import base.StridedReductionPartition.
Import ListNotations.
Open Scope nat_scope.

Fixpoint strided_runtime_indices fuel start upper stride :=
  match fuel with
  | O => []
  | S fuel => if start <? upper then start::strided_runtime_indices fuel(start+stride)upper stride else []
  end.

Lemma strided_runtime_indices_lower : forall fuel start upper stride index,
  In index(strided_runtime_indices fuel start upper stride) ->start<=index.
Proof.
  induction fuel;intros start upper stride index Member;cbn [strided_runtime_indices] in Member;[contradiction|].
  destruct(start<?upper);[|contradiction];destruct Member as[<-|Member];[lia|].
  specialize(IHfuel _ _ _ _ Member);lia.
Qed.

Theorem strided_runtime_indices_sorted : forall fuel start upper stride,
  0<stride ->StronglySorted Nat.lt(strided_runtime_indices fuel start upper stride).
Proof.
  induction fuel;intros start upper stride Positive;cbn [strided_runtime_indices];[constructor|].
  destruct(start<?upper);[|constructor];constructor.
  - apply IHfuel;exact Positive.
  - apply Forall_forall;intros index Member.
    pose proof(strided_runtime_indices_lower fuel(start+stride)upper stride index Member);lia.
Qed.

Theorem strided_runtime_indices_member : forall fuel start upper stride index,
  0<stride ->upper<=start+fuel*stride ->
  (In index(strided_runtime_indices fuel start upper stride) <->
    start<=index<upper /\exists round,index=start+round*stride).
Proof.
  induction fuel;intros start upper stride index Positive Budget;cbn [strided_runtime_indices].
  - split;[contradiction|intros[[Low High]Round];nia].
  - destruct(start<?upper)eqn:Active.
    + apply Nat.ltb_lt in Active;cbn [In].
      rewrite IHfuel by nia;split.
      * intros[<-|[[Low High][round Round]]].
        -- split;[lia|exists 0;nia].
        -- split;[lia|exists(S round);nia].
      * intros[[Low High][round Round]].
        destruct round as[|round].
        -- left;nia.
        -- right;split;[nia|exists round;nia].
    + apply Nat.ltb_ge in Active;split;[contradiction|intros[[Low High]Round];lia].
Qed.

Lemma strongly_sorted_natural_seq : forall count start,
  StronglySorted Nat.lt(seq start count).
Proof.
  induction count;intros start;cbn;constructor.
  - apply IHcount.
  - apply Forall_forall;intros index Member;apply in_seq in Member;lia.
Qed.

Lemma strongly_sorted_natural_filter : forall predicate items,
  StronglySorted Nat.lt items ->StronglySorted Nat.lt(filter predicate items).
Proof.
  intros predicate items Sorted;induction Sorted as[|item items Sorted IH Later];cbn;[constructor|].
  destruct(predicate item);[constructor|exact IH].
  - exact IH.
  - apply Forall_forall;intros index Member;apply filter_In in Member as[Member True].
    apply(proj1(Forall_forall _ _)Later);exact Member.
Qed.

Lemma strongly_sorted_natural_same_members : forall left right,
  StronglySorted Nat.lt left ->StronglySorted Nat.lt right ->
  (forall item,In item left <->In item right) ->left=right.
Proof.
  intros left;induction left as[|a left IH];intros right Left Right Same.
  - destruct right as[|b right];[reflexivity|].
    specialize(Same b);cbn in Same;tauto.
  - destruct right as[|b right].
    + specialize(Same a);cbn in Same;tauto.
    + inversion Left as[|item items LeftTail LeftLater];subst.
      inversion Right as[|item items RightTail RightLater];subst.
      assert(Equal:a=b).
      { destruct(Nat.eq_dec a b)as[Equal|Different];[exact Equal|].
        assert(A:In a right).
        { pose proof(proj1(Same a)(or_introl eq_refl))as Member;destruct Member as[Equal|Member];[congruence|exact Member]. }
        assert(B:In b left).
        { pose proof(proj2(Same b)(or_introl eq_refl))as Member;destruct Member as[Equal|Member];[congruence|exact Member]. }
        pose proof(proj1(Forall_forall _ _)LeftLater b B).
        pose proof(proj1(Forall_forall _ _)RightLater a A);lia. }
      subst b;f_equal;apply IH;[exact LeftTail|exact RightTail|].
      intros item;specialize(Same item);cbn in Same;split;intros Member.
      * assert(Different:item<>a).
        { pose proof(proj1(Forall_forall _ _)LeftLater item Member);lia. }
        destruct(proj1 Same(or_intror Member))as[Equal|Found];[congruence|exact Found].
      * assert(Different:item<>a).
        { pose proof(proj1(Forall_forall _ _)RightLater item Member);lia. }
        destruct(proj2 Same(or_intror Member))as[Equal|Found];[congruence|exact Found].
Qed.

Theorem strided_runtime_indices_are_source_lane : forall fuel lanes count lane,
  0<lanes ->lane<lanes ->count<=lane+fuel*lanes ->
  strided_runtime_indices fuel lane count lanes=nth lane(strided_reduction_indices lanes count)[].
Proof.
  intros fuel lanes count lane Positive Lane Budget.
  apply strongly_sorted_natural_same_members.
  - apply strided_runtime_indices_sorted;exact Positive.
  - rewrite strided_reduction_lane_filter by assumption.
    apply strongly_sorted_natural_filter;apply strongly_sorted_natural_seq.
  - intros index;rewrite strided_runtime_indices_member by assumption.
    rewrite strided_reduction_lane_index by assumption;split.
    + intros[[Low High][round Index]];split;[exact High|].
      rewrite Index,Nat.mod_add by lia;apply Nat.mod_small;exact Lane.
    + intros[High Remainder].
      pose proof(Nat.div_mod index lanes ltac:(lia))as Division.
      rewrite Remainder in Division;split;[nia|exists(index/lanes);nia].
Qed.

Theorem strided_runtime_source_count_fuel : forall lanes count lane,
  0<lanes ->lane<lanes ->
  strided_runtime_indices count lane count lanes=nth lane(strided_reduction_indices lanes count)[].
Proof. intros;apply strided_runtime_indices_are_source_lane;try assumption;nia. Qed.
