(** Event alignment retains memory pairs and whole publication batches in order. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.machine Require Import ByteMemory Barrier Trace AccessEvents.
From Kcert.Analyses Require Import coalesce.CoalescedMappedEvents coalesce.CoalescedBarrierBlocks.
From Kcert.Analyses Require Import coalesce.CoalescedOwnerMapping.
From Kcert.Forms.coalesce_workgroups Require Import CoalescedPublicationMapping CoalescedReleaseTrace.
Import ListNotations.
Inductive coalesced_trace_alignment limits groups original callers keys:list machine_event->list machine_event->Prop:=
 |CoalescedAlignedEmpty:coalesced_trace_alignment limits groups original callers keys[][]
 |CoalescedAlignedMemory:forall old new old_rest new_rest,
   coalesced_event_mapping groups callers keys old new->coalesced_owner_mapping limits groups original(event_owner old)(event_owner new)->
   coalesced_trace_alignment limits groups original callers keys old_rest new_rest->
   coalesced_trace_alignment limits groups original callers keys(MemoryEvent old::old_rest)(MemoryEvent new::new_rest)
 |CoalescedAlignedPublication:forall old new old_rest new_rest,
   map publication_block old=coalesced_child_blocks groups(publication_block new)->
   Forall(fun publication=>coalesced_publication_mapping limits groups original publication new)old->
   coalesced_trace_alignment limits groups original callers keys old_rest new_rest->
   coalesced_trace_alignment limits groups original callers keys(map PublicationEvent old++old_rest)(PublicationEvent new::new_rest).
Theorem coalesced_trace_alignment_append:forall limits groups original callers keys old new later after,
 coalesced_trace_alignment limits groups original callers keys old new->coalesced_trace_alignment limits groups original callers keys later after->
 coalesced_trace_alignment limits groups original callers keys(old++later)(new++after).
Proof.
 intros limits groups original callers keys old new later after Aligned;induction Aligned;intros Tail;cbn.
 - exact Tail.
 - apply CoalescedAlignedMemory;[exact H|exact H0|apply IHAligned;exact Tail].
 - rewrite <-app_assoc;apply CoalescedAlignedPublication;[exact H|exact H0|apply IHAligned;exact Tail].
Qed.
Theorem coalesced_memory_pairing_alignment:forall limits groups original callers keys old new,
 Forall2(fun old new=>exists first second,old=MemoryEvent first /\new=MemoryEvent second /\
 coalesced_event_mapping groups callers keys first second /\coalesced_owner_mapping limits groups original(event_owner first)(event_owner second))old new->
 coalesced_trace_alignment limits groups original callers keys old new.
Proof.
 intros limits groups original callers keys old new Paired;induction Paired;[constructor|].
 destruct H as[first[second[First[Second[Memory Owners]]]]];subst x y;econstructor;eassumption.
Qed.
Theorem coalesced_release_fragment_alignment:forall limits groups original callers keys schedule old new,
 coalesced_release_trace_fragment limits groups original schedule old new->
 coalesced_trace_alignment limits groups original callers keys old new.
Proof.
 intros limits groups original callers keys schedule old new[parent[before[after[Schedule[Old[New[Blocks[Block Publications]]]]]]]].
 subst old new;rewrite <-Block in Blocks;replace(map PublicationEvent before)with(map PublicationEvent before++[])by apply app_nil_r.
 econstructor;[exact Blocks|exact Publications|constructor].
Qed.
