(** * Byte conflict order for one actual publication boundary. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory AccessEvents Interleaving Trace Barrier Ordering PhaseAdmission.
From Kcert.Analyses Require Import collective.BlockPhaseConflicts.
Import ListNotations.
Definition published_block_trace before publication after :=map MemoryEvent before++PublicationEvent publication::map MemoryEvent after.
Lemma published_block_trace_memory_index : forall before publication after index event,
  nth_error(published_block_trace before publication after)index=Some(MemoryEvent event) ->
  ((index<length before)%nat /\nth_error before index=Some event) \/
  exists suffix,index=(length before+1+suffix)%nat /\nth_error after suffix=Some event.
Proof.
  intros before publication after index event At;unfold published_block_trace in At.
  destruct(lt_dec index(length before))as [Before|After].
  - left;split;[exact Before|]. rewrite nth_error_app1 in At by(rewrite length_map;exact Before).
    rewrite nth_error_map in At;destruct(nth_error before index)eqn:Lookup;[inversion At;subst;reflexivity|discriminate].
  - rewrite nth_error_app2 in At by(rewrite length_map;lia);rewrite length_map in At.
    destruct(index-length before)%nat as [|suffix]eqn:Difference;[discriminate|].
    cbn [nth_error]in At;rewrite nth_error_map in At;destruct(nth_error after suffix)eqn:Lookup;[|discriminate].
    inversion At;subst;right;exists suffix;split;[lia|exact Lookup].
Qed.
Lemma published_block_trace_publication_index : forall before publication after,
  nth_error(published_block_trace before publication after)(length before)=Some(PublicationEvent publication).
Proof. intros;unfold published_block_trace;rewrite nth_error_app2,length_map by(rewrite length_map;lia);rewrite Nat.sub_diag;reflexivity. Qed.
Theorem one_block_publication_trace_ordered : forall iw cfg memory before publication after leader,
  allocations_disjoint memory ->Forall(event_valid iw cfg memory)before ->Forall pre_block_phase_event before ->
  (forall event,In event before ->context_block(event_owner event)=publication_block publication /\In(event_owner event)(publication_participants publication)) ->
  (forall event,In event after ->event_owner event=leader) ->
  context_block leader=publication_block publication ->In leader(publication_participants publication) ->
  phase_ordered_trace(published_block_trace before publication after).
Proof.
  intros iw cfg memory before publication after leader Disjoint BeforeValid BeforeKinds BeforeOwners AfterLeader LeaderBlock LeaderMember
    i j a b Less AtA AtB Conflict.
  pose proof(published_block_trace_memory_index _ _ _ _ _ AtA)as IndexA.
  pose proof(published_block_trace_memory_index _ _ _ _ _ AtB)as IndexB.
  destruct IndexA as [[BoundA BeforeA]|[sa[BoundA AfterA]]];destruct IndexB as [[BoundB BeforeB]|[sb[BoundB AfterB]]].
  - destruct(owner_eqb(event_owner a)(event_owner b))eqn:Same.
    + eapply ProgramOrder;[exact Less|exact AtA|exact AtB|apply owner_eqb_spec;exact Same].
    + exfalso;eapply distinct_pre_block_events_do_not_conflict;[exact Disjoint| | | | | |exact Conflict].
      * apply(proj1(Forall_forall _ _)BeforeValid);eapply nth_error_In;exact BeforeA.
      * apply(proj1(Forall_forall _ _)BeforeValid);eapply nth_error_In;exact BeforeB.
      * apply(proj1(Forall_forall _ _)BeforeKinds);eapply nth_error_In;exact BeforeA.
      * apply(proj1(Forall_forall _ _)BeforeKinds);eapply nth_error_In;exact BeforeB.
      * intros Equal;rewrite Equal,(proj2(owner_eqb_spec _ _)eq_refl)in Same;discriminate.
  - destruct(BeforeOwners a(nth_error_In _ _ BeforeA))as [Block Member].
    assert(OwnerB:event_owner b=leader)by(apply AfterLeader;eapply nth_error_In;exact AfterB).
    eapply BlockPublicationOrder with(k:=length before)(p:=publication);[lia|exact AtA|apply published_block_trace_publication_index|exact AtB|].
    unfold publication_orders;rewrite OwnerB;repeat split;assumption.
  - lia.
  - eapply ProgramOrder;[exact Less|exact AtA|exact AtB|].
    rewrite(AfterLeader a(nth_error_In _ _ AfterA)),(AfterLeader b(nth_error_In _ _ AfterB));reflexivity.
Qed.
