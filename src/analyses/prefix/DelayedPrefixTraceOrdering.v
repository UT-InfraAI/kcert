(** Delayed prefix stores and immutable reads keep the source's conflict order. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.machine Require Import ByteMemory AccessEvents Interleaving Barrier Trace Ordering PhaseAdmission.
From Kcert.Analyses Require Import admission.PrefixIndependenceAdmission.
Import ListNotations.
Inductive delayed_prefix_event:=
 |DelayedCallerRead:byte_access_event->delayed_prefix_event
 |DelayedPrefixStore:byte_access_event->delayed_prefix_event
 |DelayedSourceEvent:machine_event->delayed_prefix_event.
Definition delayed_event_observation event:=match event with
 |DelayedCallerRead access|DelayedPrefixStore access=>MemoryEvent access|DelayedSourceEvent event=>event end.
Definition delayed_read_events events:=flat_map(fun event=>match event with DelayedCallerRead access=>[access]|_=>[]end)events.
Definition delayed_store_events events:=flat_map(fun event=>match event with DelayedPrefixStore access=>[access]|_=>[]end)events.
Definition delayed_source_guard pending event:=match event with
 |MemoryEvent access=>forall earlier,In earlier pending->~byte_conflict earlier access
 |PublicationEvent publication=>forall earlier,In earlier pending->~In(event_owner earlier)(publication_participants publication)end.
Inductive delayed_prefix_trace:list byte_access_event->list machine_event->list delayed_prefix_event->Prop:=
 |DelayedTraceDone:forall pending,delayed_prefix_trace pending[][]
 |DelayedTraceRead:forall pending source events event,
  delayed_prefix_trace pending source events->delayed_prefix_trace pending source(DelayedCallerRead event::events)
 |DelayedTraceStore:forall pending remaining source events event,
  In event pending->incl remaining pending->delayed_prefix_trace remaining source events->
  delayed_prefix_trace pending source(DelayedPrefixStore event::events)
 |DelayedTraceSubset:forall pending remaining source events,
  incl remaining pending->delayed_prefix_trace remaining source events->delayed_prefix_trace pending source events
 |DelayedTraceSource:forall pending source events event,
  delayed_source_guard pending event->delayed_prefix_trace pending source events->
  delayed_prefix_trace pending(event::source)(DelayedSourceEvent event::events).
Definition delayed_reads_safe events:=forall read event,
 In read(delayed_read_events events)->In(MemoryEvent event)(map delayed_event_observation events)->~byte_conflict read event.
Definition pending_prefix_independent pending:=forall first second,
 In first pending->In second pending->event_owner first<>event_owner second->~byte_conflict first second.
Definition pending_source_after pending source:=forall event,In event pending->check_after event[]source=true.
Theorem delayed_trace_stores_pending:forall pending source events,
 delayed_prefix_trace pending source events->incl(delayed_store_events events)pending.
Proof.
 intros pending source events Aligned;induction Aligned;intros selected Member;cbn[delayed_store_events flat_map]in Member.
 - contradiction.
 - exact(IHAligned _ Member).
 - destruct Member as[<-|Member];[exact H|apply H0;apply IHAligned;exact Member].
 - apply H;apply IHAligned;exact Member.
 - exact(IHAligned _ Member).
Qed.
Lemma delayed_after_skips_memory_prefix:forall prefix source access seen,
 check_after access seen(map MemoryEvent prefix++source)=true->check_after access seen source=true.
Proof.
 induction prefix as[|event prefix IH];intros source access seen Checked;[exact Checked|].
 cbn[map app check_after]in Checked;apply andb_true_iff in Checked as[Head Tail];apply IH;exact Tail.
Qed.
Theorem delayed_source_pending_after:forall prefix source,
 check_no_unordered_conflict(map MemoryEvent prefix++source)=true->pending_source_after prefix source.
Proof.
 induction prefix as[|head prefix IH];intros source Ordered event Member;[contradiction|].
 cbn[map app check_no_unordered_conflict]in Ordered;apply andb_true_iff in Ordered as[Head Tail].
 destruct Member as[<-|Member].
 - eapply delayed_after_skips_memory_prefix;exact Head.
 - apply(IH source Tail event Member).
Qed.
Lemma delayed_read_tail_safe:forall head events,delayed_reads_safe(head::events)->delayed_reads_safe events.
Proof.
 intros head events Safe read event Read Member;apply(Safe read event);[|right;exact Member].
 unfold delayed_read_events;cbn[flat_map];apply in_or_app;right;exact Read.
Qed.
Lemma delayed_pair_program_order:forall seen first second,
 (byte_conflict first second->event_owner first=event_owner second)->ordered_pairb seen first second=true.
Proof. intros;apply ordered_pairb_complete;intro Conflict;left;apply H;exact Conflict. Qed.
Lemma delayed_pair_no_conflict:forall seen first second,
 (~byte_conflict first second)->ordered_pairb seen first second=true.
Proof. intros;apply ordered_pairb_complete;intro Conflict;contradiction. Qed.
Lemma delayed_check_after_independent:forall events access seen,
 (forall event,In(MemoryEvent event)events->~byte_conflict access event)->check_after access seen events=true.
Proof.
 induction events as[|[event|publication]events IH];intros access seen Independent;cbn[check_after];[reflexivity| |].
 - apply andb_true_iff;split;[apply delayed_pair_no_conflict;apply Independent;left;reflexivity|
   apply IH;intros other Member;apply Independent;right;exact Member].
 - apply IH;intros other Member;apply Independent;right;exact Member.
Qed.
Lemma delayed_publication_irrelevant_pair:forall publication access,
 ~In(event_owner access)(publication_participants publication)->forall seen other,
 ordered_pairb(publication::seen)access other=ordered_pairb seen access other.
Proof.
 intros publication access Absent seen other.
 assert(Orders:publication_ordersb publication access other=false).
 { apply not_true_is_false;intro Checked;apply publication_ordersb_spec in Checked as[First[Second[Member Other]]];contradiction. }
 unfold ordered_pairb;cbn[existsb];rewrite Orders;reflexivity.
Qed.
Lemma delayed_publication_irrelevant_after:forall source publication access,
 ~In(event_owner access)(publication_participants publication)->forall seen,
 check_after access(publication::seen)source=check_after access seen source.
Proof.
 induction source as[|[other|barrier]source IH];intros publication access Absent seen;cbn[check_after];[reflexivity| |].
 - rewrite delayed_publication_irrelevant_pair by exact Absent;rewrite IH by exact Absent;reflexivity.
 - change(check_after access(publication::(seen++[barrier]))source=check_after access(seen++[barrier])source);apply IH;exact Absent.
Qed.
Theorem delayed_check_after_transport:forall pending source events,
 delayed_prefix_trace pending source events->forall access seen,
 check_after access seen source=true->
 (forall read,In read(delayed_read_events events)->~byte_conflict access read)->
 (forall stored,In stored(delayed_store_events events)->byte_conflict access stored->event_owner access=event_owner stored)->
 check_after access seen(map delayed_event_observation events)=true.
Proof.
 intros pending source events Aligned;induction Aligned;intros access seen Checked Reads Stores;cbn[map delayed_event_observation check_after];[reflexivity| | | |].
 - apply andb_true_iff;split.
   + apply delayed_pair_no_conflict;apply Reads;left;reflexivity.
   + apply IHAligned;[exact Checked|intros read Member;apply Reads;right;exact Member|exact Stores].
 - apply andb_true_iff;split.
   + apply delayed_pair_program_order;intros Conflict;apply Stores;[left;reflexivity|exact Conflict].
   + apply IHAligned;[exact Checked|exact Reads|intros stored Member;apply Stores;right;exact Member].
 - apply IHAligned;assumption.
 - destruct event as[other|publication];cbn[check_after]in Checked|-*.
   + apply andb_true_iff in Checked as[Head Tail];apply andb_true_iff;split;[exact Head|apply IHAligned;assumption].
   + apply IHAligned;assumption.
Qed.
Theorem delayed_prefix_checked_order:forall pending source events,
 delayed_prefix_trace pending source events->pending_prefix_independent pending->pending_source_after pending source->
 delayed_reads_safe events->check_no_unordered_conflict source=true->
 check_no_unordered_conflict(map delayed_event_observation events)=true.
Proof.
 intros pending source events Aligned;induction Aligned;intros Independent Future Reads Ordered;cbn[map delayed_event_observation check_no_unordered_conflict];[reflexivity| | | |].
 - apply andb_true_iff;split.
   + apply delayed_check_after_independent;intros other Member;apply(Reads event other);[left;reflexivity|right;exact Member].
   + apply IHAligned;[exact Independent|exact Future|eapply delayed_read_tail_safe;exact Reads|exact Ordered].
 - apply andb_true_iff;split.
   + eapply delayed_check_after_transport;[exact Aligned|apply Future;exact H| |].
     * intros read Member Conflict;eapply Reads;[exact Member|left;reflexivity|apply byte_conflict_symmetric;exact Conflict].
     * intros stored Member Conflict.
       destruct(owner_eqb(event_owner event)(event_owner stored))eqn:Same;[apply owner_eqb_spec;exact Same|].
       exfalso;eapply Independent;[exact H|apply H0;apply(delayed_trace_stores_pending _ _ _ Aligned);exact Member| |exact Conflict].
       intro Equal;rewrite(proj2(owner_eqb_spec _ _)Equal)in Same;discriminate.
   + apply IHAligned.
     * intros first second First Second Different;apply Independent;[apply H0;exact First|apply H0;exact Second|exact Different].
     * intros selected Member;apply Future;apply H0;exact Member.
     * eapply delayed_read_tail_safe;exact Reads.
     * exact Ordered.
 - apply IHAligned.
   + intros first second First Second Different;apply Independent;[apply H;exact First|apply H;exact Second|exact Different].
   + intros event Member;apply Future;apply H;exact Member.
   + exact Reads.
   + exact Ordered.
 - destruct event as[access|publication];cbn[check_no_unordered_conflict]in Ordered|-*.
   + apply andb_true_iff in Ordered as[Head Tail];apply andb_true_iff;split.
     * eapply delayed_check_after_transport;[exact Aligned|exact Head| |].
       -- intros read Member Conflict;eapply Reads;[exact Member|left;reflexivity|apply byte_conflict_symmetric;exact Conflict].
       -- intros stored Member Conflict;exfalso;eapply H;[apply(delayed_trace_stores_pending _ _ _ Aligned);exact Member|apply byte_conflict_symmetric;exact Conflict].
     * apply IHAligned;[exact Independent| |eapply delayed_read_tail_safe;exact Reads|exact Tail].
       intros selected Member;specialize(Future selected Member);cbn[check_after]in Future;apply andb_true_iff in Future;exact(proj2 Future).
   + apply IHAligned;[exact Independent| |eapply delayed_read_tail_safe;exact Reads|exact Ordered].
     intros selected Member;specialize(Future selected Member);cbn[check_after]in Future.
     change(check_after selected(publication::[])source=true)in Future.
     rewrite delayed_publication_irrelevant_after in Future by(apply H;exact Member);exact Future.
Qed.
Theorem delayed_prefix_phase_order:forall prefix pending source events,
 incl pending prefix->delayed_prefix_trace pending source events->delayed_reads_safe events->
 phase_ordered_trace(map MemoryEvent prefix)->phase_ordered_trace(map MemoryEvent prefix++source)->
 phase_ordered_trace(map delayed_event_observation events).
Proof.
 intros prefix pending source events Included Aligned Reads PrefixOrdered FullOrdered.
 unfold phase_ordered_trace;apply check_no_unordered_conflict_direct;eapply delayed_prefix_checked_order;[exact Aligned| | |exact Reads|].
 - intros first second First Second Different;eapply phase_ordered_prefix_cross_owner_independent;
   [exact PrefixOrdered|apply Included;exact First|apply Included;exact Second|exact Different].
 - intros event Member;eapply delayed_source_pending_after;
   [apply check_no_unordered_conflict_complete;exact FullOrdered|apply Included;exact Member].
 - apply check_no_unordered_conflict_complete;eapply phase_ordered_trace_suffix;exact FullOrdered.
Qed.

Theorem delayed_trace_prepend_source:forall batch pending source events,
 Forall(delayed_source_guard pending)batch->delayed_prefix_trace pending source events->
 delayed_prefix_trace pending(batch++source)(map DelayedSourceEvent batch++events).
Proof.
 induction batch as[|event batch IH];intros pending source events Guards Aligned;[exact Aligned|].
 inversion Guards as[|head tail Guard Rest];subst;cbn[app map];constructor;[exact Guard|apply IH;assumption].
Qed.
Lemma delayed_source_observations:forall source,
 map delayed_event_observation(map DelayedSourceEvent source)=source.
Proof. induction source;[reflexivity|cbn;rewrite IHsource;reflexivity]. Qed.
Lemma delayed_read_events_append:forall first second,
 delayed_read_events(first++second)=delayed_read_events first++delayed_read_events second.
Proof. intros;unfold delayed_read_events;apply flat_map_app. Qed.
Lemma delayed_source_reads_empty:forall source,delayed_read_events(map DelayedSourceEvent source)=[].
Proof. induction source;[reflexivity|cbn;exact IHsource]. Qed.
Lemma delayed_read_is_observed:forall events event,
 In event(delayed_read_events events)->In(MemoryEvent event)(map delayed_event_observation events).
Proof.
 induction events as[|head events IH];intros event Member;[contradiction|].
 destruct head;cbn[delayed_read_events flat_map map delayed_event_observation]in Member|-*.
 - destruct Member as[<-|Member];[left;reflexivity|right;apply IH;exact Member].
 - right;apply IH;exact Member.
 - right;apply IH;exact Member.
Qed.
