(** Mapped actual traces preserve checked conflict order. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.machine Require Import ByteMemory AccessEvents Barrier Trace Ordering PhaseAdmission TraceAdmission.
From Kcert.Analyses Require Import coalesce.CoalescedLaunch coalesce.CoalescedMemoryRelation coalesce.CoalescedMappedEvents.
From Kcert.Analyses Require Import coalesce.CoalescedOwnerMapping.
From Kcert.Forms.coalesce_workgroups Require Import CoalescedPublicationMapping CoalescedTraceAlignment.
Import ListNotations.
Definition coalesced_seen_publications limits groups original old new:=forall publication,In publication old->
 exists mapped,In mapped new /\coalesced_publication_mapping limits groups original publication mapped.
Lemma coalesced_seen_publications_append:forall limits groups original old new batch publication,
 coalesced_seen_publications limits groups original old new->
 Forall(fun first=>coalesced_publication_mapping limits groups original first publication)batch->
 coalesced_seen_publications limits groups original(old++batch)(new++[publication]).
Proof.
 intros limits groups original old new batch publication Seen Batch first Member;apply in_app_iff in Member as[Before|After].
 - destruct(Seen first Before)as[mapped[Member Mapped]];exists mapped;split;[apply in_or_app;now left|exact Mapped].
 - exists publication;split;[apply in_or_app;right;cbn;auto|apply Forall_forall with(x:=first)in Batch;assumption].
Qed.
Lemma coalesced_witnessed_order_transport:forall limits groups original old_seen new_seen a b c d,
 checked_coalesced_launch limits groups original->coalesced_seen_publications limits groups original old_seen new_seen->
 coalesced_owner_mapping limits groups original(event_owner a)(event_owner c)->
 coalesced_owner_mapping limits groups original(event_owner b)(event_owner d)->
 witnessed_order old_seen a b->witnessed_order new_seen c d.
Proof.
 intros limits groups original old_seen new_seen a b c d Checked Seen First Second[Owner|[publication[Member Order]]].
 - left;rewrite <-Owner in Second;eapply coalesced_owner_mapping_functional;eassumption.
 - destruct(Seen publication Member)as[mapped[Present Mapping]];right;exists mapped;split;[exact Present|].
   eapply coalesced_publication_orders_transport;eassumption.
Qed.
Lemma coalesced_check_after_publications:forall batch rest access seen,
 check_after access seen(map PublicationEvent batch++rest)=check_after access(seen++batch)rest.
Proof.
 induction batch as[|publication batch IH];intros rest access seen;cbn.
 - rewrite app_nil_r;reflexivity.
 - rewrite IH,<-app_assoc;reflexivity.
Qed.
Lemma coalesced_check_trace_publications:forall batch rest,
 check_no_unordered_conflict(map PublicationEvent batch++rest)=check_no_unordered_conflict rest.
Proof. induction batch;intros;cbn;[reflexivity|apply IHbatch]. Qed.
Lemma coalesced_valid_publication_tail:forall iw cfg memory batch rest,
 trace_accesses_valid iw cfg memory(map PublicationEvent batch++rest)->trace_accesses_valid iw cfg memory rest.
Proof. intros iw cfg memory batch rest Valid;apply Forall_app in Valid;exact(proj2 Valid). Qed.
Section Ordering.
Variable limits:Launch.launch_limits.
Variable groups:Z.
Variable original:Launch.launch_shape.
Variable callers:list nat.
Variable keys:list coalesced_memory_key.
Variable iw:Scalar.index_width.
Variable cfg:byte_memory_config.
Variable old_memory new_memory:byte_memory.
Hypothesis Checked:CoalescedLaunch.checked_coalesced_launch limits groups original.
Hypothesis Layout:coalesced_memory_layout groups callers keys.
Hypothesis Disjoint:allocations_disjoint new_memory.
Theorem coalesced_check_after_transport:forall old new,
 coalesced_trace_alignment limits groups original callers keys old new->forall before after a b,
 coalesced_seen_publications limits groups original before after->
 coalesced_event_mapping groups callers keys a b->coalesced_owner_mapping limits groups original(event_owner a)(event_owner b)->
 event_valid iw cfg old_memory a->event_valid iw cfg new_memory b->
 trace_accesses_valid iw cfg old_memory old->trace_accesses_valid iw cfg new_memory new->
 check_after a before old=true->check_after b after new=true.
Proof.
 intros old new Aligned;induction Aligned;intros before after a b Seen Mapping Owners OldA NewB OldValid NewValid Run.
 - reflexivity.
 - inversion OldValid as[|old_head old_tail HeadOld TailOld];subst old_head old_tail.
   inversion NewValid as[|new_head new_tail HeadNew TailNew];subst new_head new_tail.
   cbn[check_after]in Run|-*;apply andb_true_iff in Run as[Head Tail];apply andb_true_iff;split.
   + apply ordered_pairb_complete;intros Conflict.
     eapply coalesced_witnessed_order_transport;[exact Checked|exact Seen|exact Owners|exact H0|].
     eapply ordered_pairb_sound;[exact Head|].
     eapply coalesced_mapped_conflict_reflects;[exact Layout|exact Disjoint|exact OldA|exact HeadOld|exact NewB|exact HeadNew|exact Mapping|exact H|exact Conflict].
   + eapply IHAligned;eassumption.
 - rewrite coalesced_check_after_publications in Run;cbn[check_after].
   eapply IHAligned with(before:=before++old);[eapply coalesced_seen_publications_append;[exact Seen|exact H0]|exact Mapping|exact Owners|exact OldA|exact NewB| | |exact Run].
   + eapply coalesced_valid_publication_tail;exact OldValid.
   + inversion NewValid;assumption.
Qed.
Theorem coalesced_checked_trace_order_transport:forall old new,
 coalesced_trace_alignment limits groups original callers keys old new->
 trace_accesses_valid iw cfg old_memory old->trace_accesses_valid iw cfg new_memory new->
 check_no_unordered_conflict old=true->check_no_unordered_conflict new=true.
Proof.
 intros old new Aligned;induction Aligned;intros OldValid NewValid Run;[reflexivity| |].
 - inversion OldValid as[|old_head old_tail HeadOld TailOld];subst old_head old_tail.
   inversion NewValid as[|new_head new_tail HeadNew TailNew];subst new_head new_tail.
   cbn[check_no_unordered_conflict]in Run|-*;apply andb_true_iff in Run as[Head Tail];apply andb_true_iff;split.
   + eapply coalesced_check_after_transport;[exact Aligned| |exact H|exact H0|exact HeadOld|exact HeadNew|exact TailOld|exact TailNew|exact Head].
     intros publication Impossible;contradiction.
   + apply IHAligned;assumption.
 - rewrite coalesced_check_trace_publications in Run;cbn[check_no_unordered_conflict];apply IHAligned;[| |exact Run].
   + eapply coalesced_valid_publication_tail;exact OldValid.
   + inversion NewValid;assumption.
Qed.
Theorem coalesced_phase_trace_order_transport:forall old new,
 coalesced_trace_alignment limits groups original callers keys old new->
 trace_accesses_valid iw cfg old_memory old->trace_accesses_valid iw cfg new_memory new->
 phase_ordered_trace old->phase_ordered_trace new.
Proof.
 intros old new Aligned OldValid NewValid Ordered;unfold phase_ordered_trace;apply check_no_unordered_conflict_direct.
 eapply coalesced_checked_trace_order_transport;[exact Aligned|exact OldValid|exact NewValid|apply check_no_unordered_conflict_complete;exact Ordered].
Qed.
End Ordering.
