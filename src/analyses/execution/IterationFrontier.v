(** * A canonical serial-order frontier for grid-stride participants.
    Each owner waits at its least unexecuted index above the serial cutoff. *)
From Stdlib Require Import ZArith.ZArith Lia.
Open Scope Z_scope.

Definition iteration_frontier cutoff owner stride := cutoff+((owner-cutoff) mod stride).
Lemma iteration_frontier_bounds : forall cutoff owner stride,
  0<stride -> cutoff<=iteration_frontier cutoff owner stride<cutoff+stride.
Proof. intros;unfold iteration_frontier;pose proof (Z.mod_pos_bound (owner-cutoff) stride H);lia. Qed.
Lemma iteration_frontier_residue : forall cutoff owner stride,
  0<stride -> 0<=owner<stride -> iteration_frontier cutoff owner stride mod stride=owner.
Proof.
  intros cutoff owner stride Hstride Howner;unfold iteration_frontier.
  pose proof (Z.div_mod (owner-cutoff) stride ltac:(lia)) as E.
  replace (cutoff+(owner-cutoff) mod stride) with (owner+(-((owner-cutoff)/stride))*stride) by nia.
  rewrite Z.mod_add by lia;apply Z.mod_small;exact Howner.
Qed.
Lemma bounded_residue_unique : forall stride lower first second,
  0<stride -> lower<=first<lower+stride -> lower<=second<lower+stride ->
  first mod stride=second mod stride -> first=second.
Proof.
  intros stride lower first second Hstride Hfirst Hsecond E.
  pose proof (Z.div_mod first stride ltac:(lia)) as Ef.
  pose proof (Z.div_mod second stride ltac:(lia)) as Es.
  assert (-1<first/stride-second/stride<1) by nia.
  assert (first/stride=second/stride) by lia;nia.
Qed.
Lemma iteration_frontier_unique : forall cutoff owner stride index,
  0<stride -> 0<=owner<stride -> cutoff<=index<cutoff+stride -> index mod stride=owner ->
  iteration_frontier cutoff owner stride=index.
Proof.
  intros;eapply bounded_residue_unique;[exact H|apply iteration_frontier_bounds;exact H|exact H1|].
  rewrite iteration_frontier_residue by assumption;congruence.
Qed.
Lemma iteration_frontier_initial : forall owner stride,
  0<stride -> 0<=owner<stride -> iteration_frontier 0 owner stride=owner.
Proof. intros;unfold iteration_frontier;rewrite Z.sub_0_r,Z.mod_small by exact H0;lia. Qed.
Lemma iteration_frontier_selected : forall cutoff owner stride,
  0<stride -> 0<=owner<stride -> cutoff mod stride=owner -> iteration_frontier cutoff owner stride=cutoff.
Proof. intros;eapply iteration_frontier_unique;try assumption;lia. Qed.
Lemma iteration_frontier_waiting : forall cutoff owner stride,
  0<stride -> 0<=owner<stride -> cutoff mod stride<>owner ->
  iteration_frontier (cutoff+1) owner stride=iteration_frontier cutoff owner stride.
Proof.
  intros cutoff owner stride Hstride Howner Hother.
  pose proof (iteration_frontier_bounds cutoff owner stride Hstride) as Hbounds.
  pose proof (iteration_frontier_residue cutoff owner stride Hstride Howner) as Hresidue.
  assert (Hstrict:cutoff<iteration_frontier cutoff owner stride) by
    (destruct (Z.eq_dec cutoff (iteration_frontier cutoff owner stride));[congruence|lia]).
  eapply iteration_frontier_unique;[exact Hstride|exact Howner|lia|exact Hresidue].
Qed.
Lemma iteration_frontier_advance : forall cutoff owner stride,
  0<stride -> 0<=owner<stride -> cutoff mod stride=owner ->
  iteration_frontier (cutoff+1) owner stride=cutoff+stride.
Proof.
  intros cutoff owner stride Hstride Howner Hselected;eapply iteration_frontier_unique;[exact Hstride|exact Howner|lia|].
  replace (cutoff+stride) with (cutoff+1*stride) by ring;rewrite Z.mod_add by lia;exact Hselected.
Qed.
Lemma iteration_frontier_complete : forall cutoff upper owner stride,
  0<stride -> upper<=cutoff -> upper<=iteration_frontier cutoff owner stride.
Proof. intros;pose proof (iteration_frontier_bounds cutoff owner stride H);lia. Qed.
