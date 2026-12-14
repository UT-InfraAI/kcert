(** Dense table staging: ownership is quotient/remainder, byte stores frame
    caller allocations, and the ordinary publication barrier retains words. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory AccessEvents Barrier.
From Kcert.Analyses.publication Require Import BlockWordPublication.
Import ListNotations.
Open Scope Z_scope.
Definition lookup_owner (threads slot:nat):=Nat.modulo slot threads.
Definition lookup_round (threads slot:nat):=Nat.div slot threads.
Theorem lookup_every_slot_has_a_bounded_owner:forall threads slot,
 (0<threads)%nat->(slot<16)%nat->
 (lookup_owner threads slot<threads)%nat /\
 (lookup_round threads slot<16)%nat /\
 slot=(lookup_owner threads slot+threads*lookup_round threads slot)%nat.
Proof.
 intros threads slot Positive Bound;unfold lookup_owner,lookup_round.
 split;[apply Nat.mod_upper_bound;lia|].
 split;[eapply Nat.le_lt_trans;[apply (Nat.div_le_upper_bound slot threads slot);nia|exact Bound]|].
 pose proof(Nat.div_mod slot threads ltac:(lia));lia.
Qed.
Theorem lookup_slot_owner_is_unique:forall threads lane round other_lane other_round,
 (0<threads)%nat->(lane<threads)%nat->(other_lane<threads)%nat->
 (lane+threads*round=other_lane+threads*other_round)%nat->
 lane=other_lane /\ round=other_round.
Proof.
 intros threads lane round other_lane other_round Positive Lane Other Equal.
 assert(Rounds:round=other_round).
 { destruct(Nat.lt_trichotomy round other_round)as[Less|[Same|Greater]];nia. }
 split;nia.
Qed.
Definition lookup_initialized cfg memory id words:=
 forall slot,(slot<16)%nat->initialized_word cfg memory id (4*Z.of_nat slot)(nth slot words 0).
Theorem lookup_write_frames_every_other_slot:forall cfg memory next event id words written,
 write_event_effect cfg memory next event->event_width event=Store32->event_offset event=4*Z.of_nat written->
 (forall slot,(slot<16)%nat->slot<>written->initialized_word cfg memory id (4*Z.of_nat slot)(nth slot words 0))->
 forall slot,(slot<16)%nat->slot<>written->initialized_word cfg next id (4*Z.of_nat slot)(nth slot words 0).
Proof.
 intros cfg memory next event id words written Write Width Offset Ready slot Bound Different.
 eapply actual_lane_word_write_preserves_other_lane;[exact Write|exact Width|exact Offset|apply Ready;assumption|lia].
Qed.
Theorem lookup_publication_retains_all_sixteen_words:forall index state next cfg id words,
 release_block index state=Returned next->lookup_initialized cfg(collective_memory state)id words->
 lookup_initialized cfg(collective_memory next)id words.
Proof.
 intros index state next cfg id words Barrier Ready slot Bound.
 eapply publication_barrier_keeps_initialized_word;[exact Barrier|apply Ready;exact Bound].
Qed.
Theorem lookup_stores_preserve_complete_caller_allocation:forall cfg memory next event caller,
 write_event_effect cfg memory next event->caller<>event_allocation event->next caller=memory caller.
Proof. apply actual_write_frames_external_allocation. Qed.

Inductive lookup_store_sequence cfg id words : list nat->byte_memory->byte_memory->Prop:=
 |LookupStoresDone:forall memory,lookup_store_sequence cfg id words [] memory memory
 |LookupStoresNext:forall slot rest memory middle final event,
  write_event_effect cfg memory middle event->event_allocation event=id->
  event_width event=Store32->event_offset event=4*Z.of_nat slot->
  event_value event=Bits(Integer W32)(nth slot words 0)->
  lookup_store_sequence cfg id words rest middle final->
  lookup_store_sequence cfg id words(slot::rest)memory final.
Theorem lookup_store_sequence_frames_a_ready_slot:forall cfg id words slots memory final slot,
 lookup_store_sequence cfg id words slots memory final->~In slot slots->
 initialized_word cfg memory id(4*Z.of_nat slot)(nth slot words 0)->
 initialized_word cfg final id(4*Z.of_nat slot)(nth slot words 0).
Proof.
 intros cfg id words slots memory final slot Stores;induction Stores;intros Absent Ready;[exact Ready|].
 apply IHStores;[intros InRest;apply Absent;right;exact InRest|].
 eapply actual_lane_word_write_preserves_other_lane;[exact H|exact H1|exact H2|exact Ready|].
 intros Equal;apply Absent;left;lia.
Qed.
Theorem lookup_store_sequence_initializes_every_written_slot:forall cfg id words slots memory final,
 lookup_store_sequence cfg id words slots memory final->NoDup slots->
 forall slot,In slot slots->initialized_word cfg final id(4*Z.of_nat slot)(nth slot words 0).
Proof.
 intros cfg id words slots memory final Stores;induction Stores;intros Unique selected Member;[contradiction|].
 inversion Unique as[|head tail Absent Distinct].
 destruct Member as[Equal|Member].
 - subst selected.
   destruct(actual_write_initializes_word _ _ _ _ H H1)as[raw[Value Ready]].
   rewrite H3 in Value;injection Value as <-.
   rewrite H0,H2 in Ready.
   eapply lookup_store_sequence_frames_a_ready_slot;[exact Stores|exact Absent|exact Ready].
 - apply IHStores;assumption.
Qed.
Theorem lookup_complete_staging_is_initialized:forall cfg id words slots memory final,
 lookup_store_sequence cfg id words slots memory final->NoDup slots->
 (forall slot,(slot<16)%nat->In slot slots)->lookup_initialized cfg final id words.
Proof.
 intros cfg id words slots memory final Stores Unique Complete slot Bound.
 eapply lookup_store_sequence_initializes_every_written_slot;[exact Stores|exact Unique|apply Complete;exact Bound].
Qed.
Theorem lookup_complete_staging_frames_the_caller:forall cfg id words slots memory final caller,
 lookup_store_sequence cfg id words slots memory final->caller<>id->final caller=memory caller.
Proof.
 intros cfg id words slots memory final caller Stores;induction Stores;intros Different;[reflexivity|].
 rewrite IHStores by exact Different.
 eapply actual_write_frames_external_allocation;[exact H|rewrite H0;exact Different].
Qed.
