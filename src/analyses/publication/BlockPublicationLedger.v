(** * Actual lane-word writes and the complete block release guard.
    The ledger is an internal inductive invariant of emitted memory events. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory MemoryEquivalence AccessEvents LaunchContext Interleaving Barrier BlockCommutation.
From Kcert.Analyses Require Import publication.BlockWordPublication.
Import ListNotations.
Open Scope Z_scope.
Definition published_lane_word iw cfg memory id lane := exists raw,
  initialized_word cfg memory id(4*lane)raw /\value_well_formed iw(Bits(Integer W32)raw).
Definition published_lane_set iw cfg memory id lanes : Prop := forall lane,In lane lanes ->published_lane_word iw cfg memory id lane.
Lemma published_lane_set_empty : forall iw cfg memory id,published_lane_set iw cfg memory id[].
Proof. intros iw cfg memory id lane Empty;contradiction. Qed.
Theorem actual_dense_publication_extends_ledger : forall iw cfg memory next event id lane lanes raw,
  write_event_effect cfg memory next event ->event_allocation event=id ->event_width event=Store32 ->event_offset event=4*lane ->
  event_value event=Bits(Integer W32)raw ->value_well_formed iw(Bits(Integer W32)raw) ->
  published_lane_set iw cfg memory id lanes ->published_lane_set iw cfg next id(lane::lanes).
Proof.
  intros iw cfg memory next event id lane lanes raw Effect Allocation Width Offset Value Wellformed Ledger other Member.
  destruct Member as [Same|Member];[subst other|].
  - destruct(actual_write_initializes_word _ _ _ _ Effect Width)as [stored[Stored Ready]].
    rewrite Value in Stored;inversion Stored;subst stored.
    rewrite Allocation,Offset in Ready;exists raw;auto.
  - destruct(Z.eq_dec lane other)as [Same|Different].
    + subst other;destruct(actual_write_initializes_word _ _ _ _ Effect Width)as [stored[Stored Ready]].
      rewrite Value in Stored;inversion Stored;subst stored;rewrite Allocation,Offset in Ready;exists raw;auto.
    + destruct(Ledger other Member)as [previous[Ready Valid]].
      exists previous;split;[eapply actual_lane_word_write_preserves_other_lane;eassumption|exact Valid].
Qed.
Theorem actual_dense_publication_preserves_other_ledger : forall iw cfg memory next event id lanes,
  write_event_effect cfg memory next event ->id<>event_allocation event ->published_lane_set iw cfg memory id lanes ->
  published_lane_set iw cfg next id lanes.
Proof.
  intros iw cfg memory next event id lanes Effect Different Ledger lane Member.
  destruct(Ledger lane Member)as [raw[Ready Valid]];exists raw;split;[eapply actual_write_frames_initialized_word;[exact Effect|exact Ready|left;exact Different]|exact Valid].
Qed.
Theorem actual_release_preserves_lane_ledger : forall index state next iw cfg id lanes,
  release_block index state=Returned next ->published_lane_set iw cfg(collective_memory state)id lanes ->
  published_lane_set iw cfg(collective_memory next)id lanes.
Proof.
  intros index state next iw cfg id lanes Released Ledger lane Member;destruct(Ledger lane Member)as [raw[Ready Valid]].
  exists raw;split;[eapply publication_barrier_keeps_initialized_word;eassumption|exact Valid].
Qed.
Definition waiting_lane_publication iw cfg id block state : Prop := forall thread wait,
  In thread(collective_threads state) ->block_of_thread thread=block ->collective_wait thread=Some wait ->
  published_lane_word iw cfg(collective_memory state)id
    (Z.of_N(context_thread(physical_access_context(thread_context(collective_thread thread))))).
Theorem actual_complete_release_has_published_lane : forall index state next iw cfg id selected wait,
  release_block index state=Returned next ->nth_error(collective_threads state)index=Some selected ->collective_wait selected=Some wait ->
  waiting_lane_publication iw cfg id(block_of_thread selected)state ->
  forall lane,0<=lane<dimensions_volume(launch_block(settings_shape(collective_settings state))) ->
  published_lane_word iw cfg(collective_memory next)id lane.
Proof.
  intros index state next iw cfg id selected wait Released Selected Wait Ledger lane Range.
  destruct(release_block_guards _ _ _ Released)as [actual[arrival[Actual[Arrival[Capabilities[Complete AllWaiting]]]]]].
  rewrite Selected in Actual;inversion Actual;subst actual.
  destruct Complete as [_Complete Count].
  assert(Lane:(Z.of_nat(Z.to_nat lane)<dimensions_volume(launch_block(settings_shape(collective_settings state))))%Z).
  { rewrite Z2Nat.id by lia;lia. }
  specialize(Count(Z.to_nat lane)Lane).
  unfold collective_owners,pool_owners in Count;rewrite map_map in Count.
  apply in_map_iff in Count as [thread[Owner Member]].
  assert(Block:block_of_thread thread=block_of_thread selected).
  { unfold block_of_thread;rewrite Owner;reflexivity. }
  assert(Participant:In thread(block_participants(block_of_thread selected)(collective_threads state))).
  { apply filter_In;split;[exact Member|rewrite Block;apply N.eqb_refl]. }
  destruct(AllWaiting thread Participant)as [waiting[Waiting _]].
  specialize(Ledger thread waiting Member Block Waiting).
  unfold published_lane_word in Ledger|-*.
  destruct Ledger as [raw[Ready Valid]];exists raw;split;[|exact Valid].
  assert(LaneIdentity:Z.of_N(context_thread(physical_access_context(thread_context(collective_thread thread))))=lane).
  { rewrite Owner;cbn;rewrite <-N_nat_Z,Nat2N.id,Z2Nat.id by lia;reflexivity. }
  rewrite LaneIdentity in Ready;eapply publication_barrier_keeps_initialized_word;eassumption.
Qed.
