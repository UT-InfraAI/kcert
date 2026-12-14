(** * Descending source-derived carry-mask closure.
    Every checked step only drops flags. A successful bounded search retains
    seed safety and closes the actual body/yield transfer; failure refuses. *)
From Stdlib Require Import Lists.List Bool.Bool.
Import ListNotations.

Definition carry_mask_subset (left right:list bool) :=
  Forall2 (fun selected available=>selected=true -> available=true) left right.
Fixpoint carry_mask_eqb (left right:list bool) := match left,right with
  | [],[]=>true
  | x::xs,y::ys=>Bool.eqb x y && carry_mask_eqb xs ys
  | _,_=>false end.
Fixpoint carry_mask_meet (left right:list bool) : option (list bool) := match left,right with
  | [],[]=>Some []
  | x::xs,y::ys=>option_map (cons (x && y)) (carry_mask_meet xs ys)
  | _,_=>None end.

Lemma carry_mask_eqb_sound : forall left right,
  carry_mask_eqb left right=true -> left=right.
Proof.
  induction left as [|x xs IH];intros right H;destruct right as [|y ys];try discriminate;[reflexivity|].
  apply Bool.andb_true_iff in H as [Head Tail].
  assert (x=y) by (destruct x,y;cbn in Head;congruence).
  subst y;f_equal;apply IH;exact Tail.
Qed.
Lemma carry_mask_subset_refl : forall mask,carry_mask_subset mask mask.
Proof. induction mask;constructor;auto. Qed.
Lemma carry_mask_subset_trans : forall first second third,
  carry_mask_subset first second -> carry_mask_subset second third -> carry_mask_subset first third.
Proof.
  unfold carry_mask_subset;intros first second third H;revert third.
  induction H as [|x y xs ys Head Tail IH];intros third Other.
  - inversion Other;constructor.
  - inversion Other as [|a b rest last Next Rest];subst.
    constructor.
    + intros Selected;apply Next;apply Head;exact Selected.
    + apply IH;exact Rest.
Qed.
Lemma carry_mask_meet_subsets : forall left right combined,
  carry_mask_meet left right=Some combined ->
  carry_mask_subset combined left /\ carry_mask_subset combined right.
Proof.
  induction left as [|x xs IH];intros right combined E;destruct right as [|y ys];try discriminate.
  - inversion E;split;constructor.
  - cbn [carry_mask_meet] in E.
    destruct (carry_mask_meet xs ys) as [tail|] eqn:T;[|discriminate].
    inversion E;subst combined;destruct (IH _ _ T) as [Left Right].
    split;constructor;try assumption;intros Selected;apply Bool.andb_true_iff in Selected;tauto.
Qed.

Definition carry_mask_transfer := list bool -> option (list bool).
Definition carry_mask_step (transfer:carry_mask_transfer) current next :=
  exists yielded,transfer current=Some yielded /\ carry_mask_meet current yielded=Some next.
Theorem carry_mask_step_only_drops : forall transfer current next,
  carry_mask_step transfer current next -> carry_mask_subset next current.
Proof. intros transfer current next [yielded [_ E]];apply (proj1 (carry_mask_meet_subsets _ _ _ E)). Qed.

Fixpoint close_carry_mask fuel (transfer:carry_mask_transfer) current := match fuel with
  | O=>None
  | S fuel=>match transfer current with
    | None=>None
    | Some yielded=>match carry_mask_meet current yielded with
      | None=>None
      | Some next=>if carry_mask_eqb current next then Some current
        else close_carry_mask fuel transfer next end end end.

Theorem close_carry_mask_sound : forall fuel transfer initial final,
  close_carry_mask fuel transfer initial=Some final ->
  carry_mask_subset final initial /\
  exists yielded,transfer final=Some yielded /\ carry_mask_meet final yielded=Some final.
Proof.
  induction fuel as [|fuel IH];intros transfer initial final E;[discriminate|].
  cbn [close_carry_mask] in E.
  destruct (transfer initial) as [yielded|] eqn:Y;[|discriminate].
  destruct (carry_mask_meet initial yielded) as [next|] eqn:M;[|discriminate].
  destruct (carry_mask_eqb initial next) eqn:Same.
  - inversion E;subst final;split;[apply carry_mask_subset_refl|].
    exists yielded;split;[exact Y|].
    apply carry_mask_eqb_sound in Same;subst next;exact M.
  - destruct (IH _ _ _ E) as [Subset Closure].
    split;[|exact Closure].
    eapply carry_mask_subset_trans;[exact Subset|].
    exact (proj1 (carry_mask_meet_subsets _ _ _ M)).
Qed.
Corollary close_carry_mask_seed_subset : forall fuel transfer seed final,
  close_carry_mask fuel transfer seed=Some final -> carry_mask_subset final seed.
Proof. intros;apply (proj1 (close_carry_mask_sound _ _ _ _ H)). Qed.
Corollary close_carry_mask_body_closure : forall fuel transfer seed final,
  close_carry_mask fuel transfer seed=Some final ->
  exists yielded,transfer final=Some yielded /\ carry_mask_subset final yielded.
Proof.
  intros;destruct (proj2 (close_carry_mask_sound _ _ _ _ H)) as [yielded [Y M]].
  exists yielded;split;[exact Y|exact (proj2 (carry_mask_meet_subsets _ _ _ M))].
Qed.

