(** Finite semantic slice keys determine source event allocation identities. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.machine Require Import ByteMemory.
From Kcert.Analyses Require Import coalesce.CoalescedMemoryRelation.
Import ListNotations.
Open Scope Z_scope.
Fixpoint coalesced_event_origin keys parent slot:=match keys with
 |[]=>0%nat|key::rest=>if Nat.eqb parent(slice_parent key)&&(slot=?slice_slot key)
 then slice_source key else coalesced_event_origin rest parent slot end.
Lemma coalesced_event_origin_unique_match:forall keys parent slot source,
 (exists key,In key keys /\slice_parent key=parent /\slice_slot key=slot)->
 (forall key,In key keys->slice_parent key=parent->slice_slot key=slot->slice_source key=source)->
 coalesced_event_origin keys parent slot=source.
Proof.
 induction keys as[|head rest IH];intros parent slot source Present Unique;[destruct Present as[key[Member _]];contradiction|].
 cbn[coalesced_event_origin].
 destruct(Nat.eqb parent(slice_parent head)&&(slot=?slice_slot head))eqn:Match.
 - apply andb_true_iff in Match as[Parent Slot];apply Nat.eqb_eq in Parent;apply Z.eqb_eq in Slot.
   apply Unique;[now left|symmetry;exact Parent|symmetry;exact Slot].
 - apply IH.
   + destruct Present as[key[[Same|Member][Parent Slot]]].
     * subst key;rewrite Parent,Slot,Nat.eqb_refl,Z.eqb_refl in Match;discriminate.
     * exists key;auto.
   + intros key Member;apply Unique;now right.
Qed.
Theorem coalesced_event_origin_for_key:forall groups callers keys key,
 coalesced_memory_layout groups callers keys->In key keys->
 coalesced_event_origin keys(slice_parent key)(slice_slot key)=slice_source key.
Proof.
 intros groups callers keys key Layout Member;apply coalesced_event_origin_unique_match.
 - exists key;auto.
 - intros other Present Parent Slot;eapply slice_parent_slot_unique;eassumption.
Qed.
Theorem coalesced_event_origins_cover_sources:forall groups callers keys key,
 coalesced_memory_layout groups callers keys->In key keys->
 slice_source key=coalesced_event_origin keys(slice_parent key)(slice_slot key).
Proof. intros;symmetry;eapply coalesced_event_origin_for_key;eassumption. Qed.
