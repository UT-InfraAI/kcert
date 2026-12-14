(** Preserve source ordering when virtual owners share physical threads.
    This event law must be paired with actual execution correspondence. *)
From Stdlib Require Import Lists.List NArith.NArith ZArith.ZArith.
From Kcert.Spec.machine Require Import ByteMemory AccessEvents Barrier Trace Ordering PhaseAdmission.
From Kcert.Analyses Require Import scheduling.WorkgroupEventTransport.
Import ListNotations.
Definition project_workgroup_publication(owner_map:access_context->access_context)publication:barrier_publication:=
 {|publication_block:=publication_block publication;publication_occurrence:=publication_occurrence publication;
 publication_participants:=map owner_map(publication_participants publication)|}.
Definition project_workgroup_event owner_map event:=match event with
 |MemoryEvent access=>MemoryEvent(event_with_owner(owner_map(event_owner access))access)
 |PublicationEvent publication=>PublicationEvent(project_workgroup_publication owner_map publication)end.
Theorem projected_publication_orders:forall owner_map publication first second,
 (forall owner,context_block(owner_map owner)=context_block owner)->
 publication_orders publication first second->
 publication_orders(project_workgroup_publication owner_map publication)
 (event_with_owner(owner_map(event_owner first))first)(event_with_owner(owner_map(event_owner second))second).
Proof.
 intros owner_map publication first second Block[First[Second[InFirst InSecond]]].
 unfold publication_orders,project_workgroup_publication;cbn[event_with_owner event_owner publication_block publication_participants].
 rewrite!Block;repeat split;try assumption;apply in_map;assumption.
Qed.
Theorem projected_order_edge:forall owner_map trace first second,
 (forall owner,context_block(owner_map owner)=context_block owner)->
 order_edge trace first second->order_edge(map(project_workgroup_event owner_map)trace)first second.
Proof.
 intros owner_map trace first second Block Edge;destruct Edge.
 - eapply ProgramOrder.
   + exact H.
   + rewrite nth_error_map,H0;reflexivity.
   + rewrite nth_error_map,H1;reflexivity.
   + cbn[event_with_owner event_owner];rewrite H2;reflexivity.
 - eapply BlockPublicationOrder.
   + exact H.
   + rewrite nth_error_map,H0;reflexivity.
   + rewrite nth_error_map,H1;reflexivity.
   + rewrite nth_error_map,H2;reflexivity.
   + apply projected_publication_orders;assumption.
Qed.
Theorem projected_phase_order:forall owner_map trace,
 (forall owner,context_block(owner_map owner)=context_block owner)->phase_ordered_trace trace->
 phase_ordered_trace(map(project_workgroup_event owner_map)trace).
Proof.
 intros owner_map trace Block Ordered i j first second Before First Second Conflict.
 rewrite nth_error_map in First,Second.
 destruct(nth_error trace i)as[[old_first|first_publication]|]eqn:OldFirst;try discriminate.
 destruct(nth_error trace j)as[[old_second|second_publication]|]eqn:OldSecond;try discriminate.
 injection First as <-;injection Second as <-.
 apply reowned_byte_conflict in Conflict.
 apply projected_order_edge;[exact Block|].
 eapply Ordered;[exact Before|exact OldFirst|exact OldSecond|exact Conflict].
Qed.
Corollary projected_phase_order_check:forall owner_map trace,
 (forall owner,context_block(owner_map owner)=context_block owner)->phase_ordered_trace trace->
 check_no_unordered_conflict(map(project_workgroup_event owner_map)trace)=true.
Proof. intros;apply check_no_unordered_conflict_complete;apply projected_phase_order;assumption. Qed.
Definition coarsened_access_owner factor owner:access_context:=
 {|context_block:=context_block owner;context_thread:=N.div(context_thread owner)(Z.to_N factor)|}.
Theorem coarsened_access_owner_block:forall factor owner,
 context_block(coarsened_access_owner factor owner)=context_block owner.
Proof. reflexivity. Qed.
Corollary coarsened_phase_order:forall factor trace,phase_ordered_trace trace->
 phase_ordered_trace(map(project_workgroup_event(coarsened_access_owner factor))trace).
Proof. intros;apply projected_phase_order;[apply coarsened_access_owner_block|assumption]. Qed.
