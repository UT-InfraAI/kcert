(** * Per-output budgets with exact allocation metadata and memory framing. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import FloatingNumericalBudget.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence.
From Kcert.Spec.problem Require Import FloatingObservation.
Open Scope Z_scope.

Definition numerical_memory_observation order slots budget (left right:byte_memory) : Prop :=
  memory_headers_equiv left right /\ memory_framing slots left right /\
  forall slot,In slot slots -> exists x y,
    floating_slot_value order left slot=Some x /\
    floating_slot_value order right slot=Some y /\
    floating_budget_equiv (output_format slot) (budget slot) x y.

(** Exact stages also cover outputs which have not been initialized. *)
Definition budgeted_memory_observation order slots budget left right : Prop :=
  (forall slot,In slot slots -> 0<=budget slot) /\
  (byte_memory_equiv left right \/ numerical_memory_observation order slots budget left right).

Theorem numerical_observation_monotone : forall order slots small large left right,
  (forall slot,In slot slots -> small slot<=large slot) ->
  numerical_memory_observation order slots small left right ->
  numerical_memory_observation order slots large left right.
Proof.
  intros order slots small large left right Hle [Hh [Hf Hs]].
  split;[exact Hh|]. split;[exact Hf|]. intros slot Hin.
  destruct (Hs slot Hin) as [x [y [Ex [Ey Hr]]]]. exists x,y.
  split;[exact Ex|]. split;[exact Ey|]. eapply floating_budget_monotone;[apply Hle;exact Hin|exact Hr].
Qed.
Theorem numerical_observation_trans : forall order slots first second left middle right,
  numerical_memory_observation order slots first left middle ->
  numerical_memory_observation order slots second middle right ->
  numerical_memory_observation order slots (fun slot=>first slot+second slot) left right.
Proof.
  intros order slots first second left middle right [Hh [Hf Hs]] [Hh' [Hf' Hs']].
  split;[eapply memory_headers_equiv_trans;eassumption|].
  split;[eapply memory_framing_trans;eassumption|]. intros slot Hin.
  destruct (Hs slot Hin) as [x [y [Ex [Ey Hr]]]].
  destruct (Hs' slot Hin) as [y' [z [Ey' [Ez Hr']]]].
  rewrite Ey in Ey';inversion Ey';subst y'. exists x,z.
  split;[exact Ex|]. split;[exact Ez|]. eapply floating_budget_trans;eassumption.
Qed.
Theorem numerical_observation_transport : forall order slots budget left right left' right',
  byte_memory_equiv left left' -> byte_memory_equiv right right' ->
  numerical_memory_observation order slots budget left right ->
  numerical_memory_observation order slots budget left' right'.
Proof.
  intros order slots budget left right left' right' El Er [Hh [Hf Hs]]. split.
  - intros id;specialize (El id);specialize (Er id);specialize (Hh id).
    destruct (left id),(left' id),(right id),(right' id);try contradiction;
      try exact I;destruct El as [El _];destruct Er as [Er _];congruence.
  - split.
    + intros id address Ho;specialize (El id);specialize (Er id);specialize (Hf id address Ho).
      destruct (left id),(left' id),(right id),(right' id);try contradiction;
        try exact I;destruct El as [_ El];destruct Er as [_ Er];
        specialize (El address);specialize (Er address);congruence.
    + intros slot Hin;destruct (Hs slot Hin) as [x [y [Ex [Ey Hr]]]]. exists x,y.
      rewrite <-(floating_slot_value_byte_equiv order left left' slot El),
        <-(floating_slot_value_byte_equiv order right right' slot Er);auto.
Qed.
Theorem budgeted_observation_exact : forall order slots budget left right,
  (forall slot,In slot slots -> 0<=budget slot) -> byte_memory_equiv left right ->
  budgeted_memory_observation order slots budget left right.
Proof. intros;split;[exact H|left;exact H0]. Qed.
Theorem budgeted_observation_monotone : forall order slots small large left right,
  (forall slot,In slot slots -> small slot<=large slot) ->
  budgeted_memory_observation order slots small left right ->
  budgeted_memory_observation order slots large left right.
Proof.
  intros order slots small large left right Hle [Hp [He|Hn]];
    split;try (intros slot Hin;specialize (Hp slot Hin);specialize (Hle slot Hin);lia).
  - left;exact He.
  - right;eapply numerical_observation_monotone;eassumption.
Qed.
Theorem budgeted_observation_trans : forall order slots first second left middle right,
  budgeted_memory_observation order slots first left middle ->
  budgeted_memory_observation order slots second middle right ->
  budgeted_memory_observation order slots (fun slot=>first slot+second slot) left right.
Proof.
  intros order slots first second left middle right [Hp Hfirst] [Hq Hsecond].
  split;[intros slot Hin;specialize (Hp slot Hin);specialize (Hq slot Hin);lia|].
  destruct Hfirst as [He|Hn];destruct Hsecond as [He'|Hn'].
  - left;eapply byte_memory_equiv_trans;eassumption.
  - right;eapply numerical_observation_monotone with (small:=second).
    + intros slot Hin;specialize (Hp slot Hin);lia.
    + eapply numerical_observation_transport;[apply byte_memory_equiv_sym;exact He|apply byte_memory_equiv_refl|exact Hn'].
  - right;eapply numerical_observation_monotone with (small:=first).
    + intros slot Hin;specialize (Hq slot Hin);lia.
    + eapply numerical_observation_transport;[apply byte_memory_equiv_refl|exact He'|exact Hn].
  - right;eapply numerical_observation_trans;eassumption.
Qed.
Theorem budgeted_observation_nonoutput_exact : forall order slots budget left right id address a b,
  budgeted_memory_observation order slots budget left right ->
  left id=Some a -> right id=Some b -> ~floating_output_byte slots id address ->
  allocation_header a=allocation_header b /\ allocation_cells a address=allocation_cells b address.
Proof.
  intros order slots budget left right id address a b [_ [He|[Hh [Hf _]]]] Ea Eb Ho.
  - specialize (He id);rewrite Ea,Eb in He;split;[exact (proj1 He)|exact (proj2 He address)].
  - specialize (Hh id);specialize (Hf id address Ho);rewrite Ea,Eb in Hh,Hf;auto.
Qed.
