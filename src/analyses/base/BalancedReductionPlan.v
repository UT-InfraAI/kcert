(** Static pairwise plans preserve the complete ordered list of leaves. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
Import ListNotations.
Inductive reduction_plan:=ReductionLeaf(index:nat)|ReductionJoin(lhs rhs:reduction_plan).
Fixpoint reduction_plan_leaves tree:=match tree with
 |ReductionLeaf index=>[index]|ReductionJoin lhs rhs=>reduction_plan_leaves lhs++reduction_plan_leaves rhs end.
Fixpoint reduction_plan_depth tree:=match tree with
 |ReductionLeaf _=>0|ReductionJoin lhs rhs=>S(Nat.max(reduction_plan_depth lhs)(reduction_plan_depth rhs))end.
Fixpoint reduction_plan_joins tree:=match tree with
 |ReductionLeaf _=>0|ReductionJoin lhs rhs=>S(reduction_plan_joins lhs+reduction_plan_joins rhs)end.
Fixpoint reduction_plan_pairs forest:=match forest with
 |first::second::rest=>ReductionJoin first second::reduction_plan_pairs rest
 |_=>forest end.
Fixpoint reduce_plan fuel forest:=match forest with
 |[tree]=>Some tree
 |[]=>None
 |_=>match fuel with O=>None|S fuel=>reduce_plan fuel(reduction_plan_pairs forest)end end.
Definition balanced_reduction_plan lanes:=reduce_plan lanes(map ReductionLeaf(seq 0 lanes)).
Theorem reduction_plan_pairs_leaves:forall forest,
 concat(map reduction_plan_leaves(reduction_plan_pairs forest))=concat(map reduction_plan_leaves forest).
Proof.
 fix IH 1;intros[|first[|second rest]];try reflexivity.
 cbn[reduction_plan_pairs map concat reduction_plan_leaves];rewrite IH,app_assoc;reflexivity.
Qed.
Theorem reduce_plan_leaves:forall fuel forest tree,
 reduce_plan fuel forest=Some tree->reduction_plan_leaves tree=concat(map reduction_plan_leaves forest).
Proof.
 induction fuel as[|fuel IH];intros[|first[|second rest]]tree Run;cbn[reduce_plan]in Run;try discriminate.
 - injection Run as Equal;subst tree;cbn;symmetry;apply app_nil_r.
 - injection Run as Equal;subst tree;cbn;symmetry;apply app_nil_r.
 - rewrite(IH _ _ Run),reduction_plan_pairs_leaves;reflexivity.
Qed.
Lemma reduction_leaf_forest:forall indices,concat(map reduction_plan_leaves(map ReductionLeaf indices))=indices.
Proof. induction indices;cbn;[reflexivity|rewrite IHindices;reflexivity]. Qed.
Theorem balanced_reduction_plan_covers:forall lanes tree,
 balanced_reduction_plan lanes=Some tree->reduction_plan_leaves tree=seq 0 lanes.
Proof. intros lanes tree Run;apply reduce_plan_leaves in Run;rewrite reduction_leaf_forest in Run;exact Run. Qed.
Theorem reduction_plan_leaf_join_count:forall tree,length(reduction_plan_leaves tree)=S(reduction_plan_joins tree).
Proof. induction tree;cbn;[reflexivity|rewrite length_app,IHtree1,IHtree2;lia]. Qed.
Theorem balanced_reduction_plan_join_count:forall lanes tree,
 balanced_reduction_plan lanes=Some tree->S(reduction_plan_joins tree)=lanes.
Proof. intros;pose proof(balanced_reduction_plan_covers _ _ H)as Leaves;pose proof(reduction_plan_leaf_join_count tree);rewrite Leaves,length_seq in H0;lia. Qed.
Theorem balanced_reduction_plan_unique:forall lanes tree,
 balanced_reduction_plan lanes=Some tree->NoDup(reduction_plan_leaves tree).
Proof. intros;rewrite(balanced_reduction_plan_covers _ _ H);apply seq_NoDup. Qed.
