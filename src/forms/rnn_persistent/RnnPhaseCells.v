(** * Initialized words after a phase's writes (milestone 8)

    [written_readable]: if every byte of a word is covered by at least one write of an event list, and every
    covering write stores valid bytes, the word is initialized ([readable]) after the writes, whatever the
    memory held before. This is how a frozen memory of the plan gets the shared words a phase reads: they were
    stored in an earlier block phase (by a lane of the same block), and stores always write valid bytes. *)

From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory AccessEvents.
From Kcert.Analyses.phases Require Import PhaseRun WordMemory WordCells ViewAccess.
From Kcert.Forms.rnn_persistent Require Import RnnPhaseThread.
Import ListNotations.
Open Scope Z_scope.

Lemma apply_writes_snoc : forall memory events event,
  apply_writes memory (events ++ [event]) = write_event (apply_writes memory events) event.
Proof. intros; rewrite apply_writes_app; reflexivity. Qed.

Lemma last_write_cell : forall memory id offset events,
  memory id <> None -> cell_writes id offset events <> [] ->
  (forall event, In event (cell_writes id offset events) ->
    exists b, nth_error (event_bytes event) (Z.to_nat (offset - event_offset event)) = Some b /\ byte_valid b) ->
  exists b, phase_cell (apply_writes memory events) id offset = Some b /\ byte_valid b.
Proof.
  intros memory id offset events Present Nonempty Valid.
  rewrite (apply_writes_cell_filter events memory memory id offset (conj (fun x => x) (fun x => x)) eq_refl).
  assert (Writes : forall event, In event (cell_writes id offset events) -> writes_cell event id offset = true).
  { intros event Inside; unfold cell_writes in Inside; apply filter_In in Inside; exact (proj2 Inside). }
  revert Nonempty Valid Writes; generalize (cell_writes id offset events) as l.
  intros l; induction l as [|event l IH] using rev_ind; intros Nonempty Valid Writes; [contradiction|].
  rewrite apply_writes_snoc, write_event_cell, (Writes event (in_or_app l [event] event (or_intror (or_introl eq_refl)))).
  destruct (apply_writes memory l id) eqn:Found; [|exfalso; exact (apply_writes_present l memory id Present Found)].
  exact (Valid event (in_or_app l [event] event (or_intror (or_introl eq_refl)))).
Qed.

Theorem written_readable : forall memory id pos events,
  memory id <> None ->
  (forall index, (index < 4)%nat -> cell_writes id (4 * pos + Z.of_nat index) events <> []) ->
  (forall index event, (index < 4)%nat -> In event (cell_writes id (4 * pos + Z.of_nat index) events) ->
    exists b, nth_error (event_bytes event) (Z.to_nat (4 * pos + Z.of_nat index - event_offset event)) = Some b /\ byte_valid b) ->
  readable (apply_writes memory events) id pos.
Proof.
  intros memory id pos events Present Cov Valid.
  destruct (last_write_cell memory id (4 * pos + Z.of_nat 0) events Present (Cov 0%nat ltac:(lia)) (fun e => Valid 0%nat e ltac:(lia))) as [b0 [C0 V0]].
  destruct (last_write_cell memory id (4 * pos + Z.of_nat 1) events Present (Cov 1%nat ltac:(lia)) (fun e => Valid 1%nat e ltac:(lia))) as [b1 [C1 V1]].
  destruct (last_write_cell memory id (4 * pos + Z.of_nat 2) events Present (Cov 2%nat ltac:(lia)) (fun e => Valid 2%nat e ltac:(lia))) as [b2 [C2 V2]].
  destruct (last_write_cell memory id (4 * pos + Z.of_nat 3) events Present (Cov 3%nat ltac:(lia)) (fun e => Valid 3%nat e ltac:(lia))) as [b3 [C3 V3]].
  exists [b0; b1; b2; b3]; apply cells_word_at.
  split; [apply apply_writes_present, Present|split; [reflexivity|split; [constructor; [exact V0|constructor; [exact V1|constructor; [exact V2|constructor; [exact V3|constructor]]]]|]]].
  intros [|[|[|[|index]]]] Below; cbn [nth_error Z.of_nat]; try lia; assumption.
Qed.

(** A word store covers exactly the four bytes of its word, with valid bytes. *)
Lemma store_covers : forall owner id domain base position raw cfg index other offset,
  (index < 4)%nat ->
  writes_cell (word_event owner WriteAccess id domain base position (Bits (Integer W32) raw) (flat_store_bytes cfg raw)) other offset = true ->
  exists b, nth_error (flat_store_bytes cfg raw) (Z.to_nat (offset - 4 * position)) = Some b /\ byte_valid b.
Proof.
  intros owner id domain base position raw cfg index other offset _ W.
  destruct (store_bytes_shape cfg raw) as [Len Valid].
  rewrite word_writes_cell in W by exact Len; rewrite !Bool.andb_true_iff, Z.leb_le, Z.ltb_lt in W.
  destruct W as [[[_ _] Lo] Hi].
  destruct (nth_error (flat_store_bytes cfg raw) (Z.to_nat (offset - 4 * position))) as [b|] eqn:N.
  - exists b; split; [reflexivity|]; rewrite Forall_forall in Valid; apply Valid; eapply nth_error_In; exact N.
  - apply nth_error_None in N; rewrite Len in N; lia.
Qed.
