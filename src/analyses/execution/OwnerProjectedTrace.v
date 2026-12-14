(** Exact byte events and covered publications retain ordered traces under an owner projection. *)
From Stdlib Require Import Lists.List NArith.NArith Lia.
From Kcert.Spec.machine Require Import ByteMemory AccessEvents Barrier Trace Ordering PhaseAdmission.
From Kcert.Analyses Require Import scheduling.WorkgroupEventTransport.
Import ListNotations.
Section Projection.
Variable owner_map:access_context->access_context.
Variable block_map:N->N.
Hypothesis Blocks:forall owner,context_block(owner_map owner)=block_map(context_block owner).
Definition owner_projected_publication(first second:barrier_publication):=
 publication_block second=block_map(publication_block first) /\
 forall owner,In owner(publication_participants first)->In(owner_map owner)(publication_participants second).
Inductive owner_projected_event:machine_event->machine_event->Prop:=
 |OwnerProjectedMemory:forall event,owner_projected_event(MemoryEvent event)
 (MemoryEvent(event_with_owner(owner_map(event_owner event))event))
 |OwnerProjectedPublication:forall first second,owner_projected_publication first second->
 owner_projected_event(PublicationEvent first)(PublicationEvent second).
Definition owner_projected_trace:=Forall2 owner_projected_event.

Lemma owner_projected_trace_lookup:forall first second,
 owner_projected_trace first second->forall index source,nth_error first index=Some source ->
 exists target,nth_error second index=Some target /\owner_projected_event source target.
Proof.
 intros first second Related;induction Related;intros[|index]source Selected;cbn in Selected;try discriminate.
 - injection Selected as <-;exists y;auto.
 - exact(IHRelated _ _ Selected).
Qed.

Lemma owner_projected_memory_lookup:forall first second,
 owner_projected_trace first second->forall index target,nth_error second index=Some(MemoryEvent target) ->
 exists source,nth_error first index=Some(MemoryEvent source) /\target=event_with_owner(owner_map(event_owner source))source.
Proof.
 intros first second Related;induction Related;intros[|index]target Selected;cbn in Selected;try discriminate.
 - injection Selected as Equal;rewrite Equal in H;inversion H;subst;eexists;split;reflexivity.
 - exact(IHRelated _ _ Selected).
Qed.

Theorem owner_projected_publication_orders:forall first second left right,
 owner_projected_publication first second->publication_orders first left right ->
 publication_orders second(event_with_owner(owner_map(event_owner left))left)(event_with_owner(owner_map(event_owner right))right).
Proof.
 intros first second left right[Block Cover][Left[Right[LeftMember RightMember]]].
 unfold publication_orders;cbn[event_with_owner event_owner];rewrite !Blocks,Left,Right,Block;repeat split;auto.
Qed.

Theorem owner_projected_order_edge:forall first second,
 owner_projected_trace first second->forall i j left right,
 nth_error first i=Some(MemoryEvent left)->nth_error first j=Some(MemoryEvent right)->
 order_edge first i j->order_edge second i j.
Proof.
 intros first second Related i j left right Left Right Ordered.
 destruct(owner_projected_trace_lookup _ _ Related _ _ Left)as[actual_left[ActualLeft LeftMap]].
 destruct(owner_projected_trace_lookup _ _ Related _ _ Right)as[actual_right[ActualRight RightMap]].
 inversion LeftMap;subst actual_left;inversion RightMap;subst actual_right.
 inversion Ordered as[? ? a b Less First Second Owners|? k ? a publication b Less First Published Second Orders];subst.
 - rewrite Left in First;injection First as <-;rewrite Right in Second;injection Second as <-.
   eapply ProgramOrder;[exact Less|exact ActualLeft|exact ActualRight|];cbn[event_with_owner event_owner];now rewrite Owners.
 - rewrite Left in First;injection First as <-;rewrite Right in Second;injection Second as <-.
   destruct(owner_projected_trace_lookup _ _ Related _ _ Published)as[actual_publication[ActualPublication PublicationMap]].
   inversion PublicationMap;subst actual_publication.
   eapply BlockPublicationOrder;[exact Less|exact ActualLeft|exact ActualPublication|exact ActualRight|].
   eapply owner_projected_publication_orders;eassumption.
Qed.

Theorem owner_projected_phase_order:forall first second,
 owner_projected_trace first second->phase_ordered_trace first->phase_ordered_trace second.
Proof.
 intros first second Related Ordered i j left right Less Left Right Conflict.
 destruct(owner_projected_memory_lookup _ _ Related _ _ Left)as[source_left[SourceLeft LeftMap]].
 destruct(owner_projected_memory_lookup _ _ Related _ _ Right)as[source_right[SourceRight RightMap]].
 rewrite LeftMap,RightMap in Conflict;apply reowned_byte_conflict in Conflict.
 eapply owner_projected_order_edge;[exact Related|exact SourceLeft|exact SourceRight|].
 eapply Ordered;eassumption.
Qed.
End Projection.
