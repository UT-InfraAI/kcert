(** * Exact decoded parameter identity for checked source transport. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import RuntimeBinding StaticTypes.
Definition parameter_pair_eqb (first second:nat*runtime_type) :=
  Nat.eqb (fst first) (fst second) && runtime_type_eqb (snd first) (snd second).
Lemma parameter_pair_eqb_spec : forall first second,parameter_pair_eqb first second=true <-> first=second.
Proof.
  intros [id ty] [next next_ty];unfold parameter_pair_eqb;cbn [fst snd];
    rewrite Bool.andb_true_iff,Nat.eqb_eq,runtime_type_eqb_spec.
  split;[intros [-> ->];reflexivity|intros H;inversion H;auto].
Qed.
