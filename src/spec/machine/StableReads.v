(** * Actual byte reads remain stable across nonconflicting reference writes
    These laws concern the reference memory relation. Visibility on a physical
    target is a separate semantic contract. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory AccessEvents Trace Ordering.
Import ListNotations.
Open Scope Z_scope.

Lemma event_valid_replace_cells : forall iw cfg m e id a cells,
  m id = Some a -> event_valid iw cfg m e ->
  event_valid iw cfg (replace_allocation m id (with_cells a cells)) e.
Proof.
  intros iw cfg m e id a cells Ha [before [Hbefore Hrest]].
  destruct (Nat.eq_dec (event_allocation e) id) as [E|E].
  - rewrite E in Hbefore. rewrite Ha in Hbefore. inversion Hbefore; subst before.
    exists (with_cells a cells). split.
    + rewrite E. apply replace_allocation_same.
    + exact Hrest.
  - exists before. split; [rewrite replace_allocation_other by exact E; exact Hbefore|exact Hrest].
Qed.
Theorem write_event_preserves_valid : forall iw cfg m next w e,
  write_event_effect cfg m next w -> event_valid iw cfg m e -> event_valid iw cfg next e.
Proof.
  intros iw cfg m next w e [_ [a [z [Ha [_ [_ Em]]]]]] He.
  rewrite Em. eapply event_valid_replace_cells; eauto.
Qed.
Theorem nonconflicting_write_preserves_read : forall iw cfg m next w r,
  event_valid iw cfg m w -> event_valid iw cfg m r ->
  write_event_effect cfg m next w -> read_event_effect iw cfg m r -> ~ byte_conflict w r ->
  event_valid iw cfg next r /\ read_event_effect iw cfg next r.
Proof.
  intros iw cfg m next w r Hwv Hrv Hw Hr Hconf.
  split; [eapply write_event_preserves_valid; eauto|].
  destruct Hw as [Hmode [a [z [Ha [Hvalue [Hbytes Em]]]]]].
  destruct Hr as [Hrmode [before [Hbefore [Hread Hdecoded]]]].
  split; [exact Hrmode|]. rewrite Em.
  destruct (Nat.eq_dec (event_allocation r) (event_allocation w)) as [E|E].
  - rewrite E in Hbefore. rewrite Ha in Hbefore. inversion Hbefore; subst before.
    exists (with_cells a (write_bytes (allocation_cells a) (event_offset w) (event_bytes w))).
    split; [rewrite E; apply replace_allocation_same|]. split; [|exact Hdecoded]. cbn.
    destruct Hwv as [wa [Hwa [Hwd [Hwb Hrest]]]].
    destruct Hrest as [_ [_ [_ [_ [Hlen _]]]]].
    rewrite Ha in Hwa. inversion Hwa; subst wa.
    destruct Hrv as [ra [Hra [Hrd [Hrb _]]]].
    rewrite E,Ha in Hra. inversion Hra; subst ra.
    assert (Hdomain : event_domain w = event_domain r) by congruence.
    pose proof (no_conflict_separates_write w r Hmode Hdomain Hconf) as Hsep.
    unfold event_end,event_address in Hsep. rewrite Hwb,Hrb in Hsep.
    rewrite read_bytes_write_disjoint; [exact Hread|]. rewrite Hlen. destruct Hsep; [right|left]; lia.
  - exists before. rewrite replace_allocation_other by exact E.
    repeat split; assumption.
Qed.
Definition trace_preserves_read (trace : list machine_event) (r : byte_access_event) : Prop :=
  forall w, In (MemoryEvent w) trace -> event_mode w = WriteAccess -> ~ byte_conflict w r.
Theorem reference_trace_preserves_read : forall iw cfg trace m next r,
  reference_trace iw cfg m trace next -> event_valid iw cfg m r -> read_event_effect iw cfg m r ->
  trace_preserves_read trace r -> event_valid iw cfg next r /\ read_event_effect iw cfg next r.
Proof.
  intros iw cfg trace m next r Htrace. induction Htrace; intros Hv Hr Hsafe.
  - auto.
  - assert (Htail : trace_preserves_read rest r).
    { intros w Hin Hwrite. apply Hsafe; [right; exact Hin|exact Hwrite]. }
    destruct H.
    + apply IHHtrace; assumption.
    + destruct (nonconflicting_write_preserves_read _ _ _ _ _ _ H Hv H0 Hr) as [Hv' Hr'].
      * apply Hsafe; [left; reflexivity|exact (proj1 H0)].
      * apply IHHtrace; assumption.
    + apply IHHtrace; assumption.
Qed.
