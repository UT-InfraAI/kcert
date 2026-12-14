(** Each participant consumes its own publication queue in source order.
    Queues from other participants can pass it when the stores are independent. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory AccessEvents Ordering Trace MemoryEquivalence Interleaving.
From Kcert.Analyses Require Import execution.PendingWriteFrame.
Import ListNotations.
Definition pending_owner_queue owner pending:=filter(fun event=>owner_eqb owner(event_owner event))pending.

Lemma pending_owner_queue_member:forall owner pending event,
 In event(pending_owner_queue owner pending)<->In event pending/\event_owner event=owner.
Proof.
 intros owner pending event;unfold pending_owner_queue;rewrite filter_In,owner_eqb_spec;split;intros[Member Equal];split;congruence.
Qed.
Theorem pending_owner_queue_head:forall pending owner event rest,
 pending_owner_queue owner pending=event::rest->exists prefix suffix,
 pending=prefix++event::suffix/\(forall earlier,In earlier prefix->event_owner earlier<>owner)/\pending_owner_queue owner suffix=rest.
Proof.
 intros pending;induction pending as[|head pending IH];intros owner event rest Queue;[discriminate|].
 unfold pending_owner_queue in Queue;cbn[filter]in Queue.
 destruct(owner_eqb owner(event_owner head))eqn:Same.
 - injection Queue as Equal Tail;subst head;exists[],pending;split;[reflexivity|];split;[intros earlier Member;contradiction|exact Tail].
 - fold(pending_owner_queue owner pending)in Queue.
   destruct(IH _ _ _ Queue)as[prefix[suffix[Decomp[Others Tail]]]].
   exists(head::prefix),suffix;split;[cbn;rewrite Decomp;reflexivity|];split;[|exact Tail].
   intros earlier[Equal|Member];[subst earlier;intro Equal;rewrite Equal in Same;rewrite(proj2(owner_eqb_spec _ _)eq_refl)in Same;discriminate|apply Others;exact Member].
Qed.
Lemma pending_owner_queue_remove_other:forall owner prefix suffix event,
 event_owner event<>owner->pending_owner_queue owner(prefix++event::suffix)=pending_owner_queue owner(prefix++suffix).
Proof.
 intros owner prefix suffix event Different;unfold pending_owner_queue;rewrite !filter_app;cbn[filter].
 destruct(owner_eqb owner(event_owner event))eqn:Same;[apply owner_eqb_spec in Same;congruence|reflexivity].
Qed.

Lemma pending_owner_queue_none:forall pending owner,
 (forall event,In event pending->event_owner event<>owner)->pending_owner_queue owner pending=[].
Proof.
 intros pending;induction pending as[|head pending IH];intros owner Others;[reflexivity|].
 unfold pending_owner_queue;cbn[filter].
 destruct(owner_eqb owner(event_owner head))eqn:Same.
 - apply owner_eqb_spec in Same;exfalso;apply(Others head(or_introl eq_refl));symmetry;exact Same.
 - apply IH;intros event Member;apply Others;right;exact Member.
Qed.

Theorem pending_owner_frame_discharge:forall iw cfg pending current ahead owner event trail after,
 pending_owner_queue owner pending=event::trail->pending_write_frame iw cfg pending current ahead->
 (forall earlier,In earlier pending->event_owner earlier<>owner->~byte_conflict earlier event)->
 reference_event_step iw cfg current(MemoryEvent event)after->
 exists remaining,pending_write_frame iw cfg remaining after ahead/\pending_owner_queue owner remaining=trail/\
 (forall other,other<>owner->pending_owner_queue other remaining=pending_owner_queue other pending).
Proof.
 intros iw cfg pending current ahead owner event trail after Queue Frame Independent Execute.
 assert(Own:event_owner event=owner).
 { apply(proj2(proj1(pending_owner_queue_member _ _ _)ltac:(rewrite Queue;left;reflexivity))). }
 destruct(pending_owner_queue_head _ _ _ _ Queue)as[prefix[suffix[Decomp[Others Tail]]]];subst pending.
 exists(prefix++suffix);split.
 - eapply pending_write_frame_discharge;[exact Frame| |exact Execute].
   intros earlier Member;apply Independent;[apply in_or_app;left;exact Member|apply Others;exact Member].
 - split.
   + unfold pending_owner_queue;rewrite filter_app.
     change(pending_owner_queue owner prefix++pending_owner_queue owner suffix=trail).
     rewrite(pending_owner_queue_none prefix owner Others);exact Tail.
   + intros other Different;symmetry;apply pending_owner_queue_remove_other;rewrite Own;congruence.
Qed.

Theorem released_block_has_no_pending_publications:forall owners pending block,
 Forall(fun event=>In(event_owner event)owners)pending->
 Forall(fun owner=>context_block owner=block->pending_owner_queue owner pending=[])owners->
 forall event,In event pending->context_block(event_owner event)<>block.
Proof.
 intros owners pending block Origin Empty event Member Same.
 pose proof(proj1(Forall_forall _ _)Origin event Member)as Owner.
 pose proof(proj1(Forall_forall _ _)Empty(event_owner event)Owner Same)as Queue.
 assert(Present:In event(pending_owner_queue(event_owner event)pending)).
 { apply pending_owner_queue_member;auto. }
 rewrite Queue in Present;contradiction.
Qed.
Theorem released_block_access_independent:forall pending block event,
 Forall(fun earlier=>event_domain earlier=WorkgroupDomain(context_block(event_owner earlier)))pending->
 (forall earlier,In earlier pending->context_block(event_owner earlier)<>block)->
 (forall selected,event_domain event=WorkgroupDomain selected->selected=block)->
 pending_access_independentb pending event=true.
Proof.
 intros pending block event Domains Released Access;apply pending_access_independentb_spec;intros earlier Member[Same Conflict].
 pose proof(proj1(Forall_forall _ _)Domains earlier Member)as Domain.
 apply(Released earlier Member);apply Access;rewrite<-Same;exact Domain.
Qed.

Lemma valid_workgroup_event_block:forall iw cfg memory event block,
 event_valid iw cfg memory event->event_domain event=WorkgroupDomain block->block=context_block(event_owner event).
Proof.
 intros iw cfg memory event block[allocation[Known[Domain[Base[Valid[[Live[Visible Rest]]Other]]]]]]Space.
 rewrite<-Domain,Space in Visible;exact Visible.
Qed.
Theorem released_block_actual_access_independent:forall iw cfg memory pending event,
 Forall(fun earlier=>event_domain earlier=WorkgroupDomain(context_block(event_owner earlier)))pending->
 (forall earlier,In earlier pending->context_block(event_owner earlier)<>context_block(event_owner event))->
 event_valid iw cfg memory event->pending_access_independentb pending event=true.
Proof.
 intros iw cfg memory pending event Domains Released Valid.
 eapply released_block_access_independent;[exact Domains|exact Released|].
 intros block Space;eapply valid_workgroup_event_block;[exact Valid|exact Space].
Qed.

Lemma pending_queues_include_all_entries:forall first second,
 (forall owner,incl(pending_owner_queue owner first)(pending_owner_queue owner second))->incl first second.
Proof.
 intros first second Queues event Member.
 apply(proj1(pending_owner_queue_member(event_owner event)second event)).
 apply Queues;apply pending_owner_queue_member;auto.
Qed.
Theorem pending_owner_queue_tail_keeps_entries:forall owner before after event rest,
 pending_owner_queue owner before=event::rest->pending_owner_queue owner after=rest->
 (forall other,other<>owner->pending_owner_queue other after=pending_owner_queue other before)->incl after before.
Proof.
 intros owner before after event rest Before After Others;apply pending_queues_include_all_entries;intros selected value Member.
 destruct(owner_eqb selected owner)eqn:Same.
 - apply owner_eqb_spec in Same;subst selected;rewrite Before,After in *;right;exact Member.
 - rewrite Others in Member;[exact Member|intro Equal;subst selected;rewrite(proj2(owner_eqb_spec _ _)eq_refl)in Same;discriminate].
Qed.
