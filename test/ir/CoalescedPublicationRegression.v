(** Actual release traces retain occurrences, participant sets, and batch order. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace TraceAdmission PhaseAdmission AccessEvents Ordering BlockCommutation CompactParticipants.
From Kcert.Spec.profiles.a100_v0 Require Import Launch.
From Kcert.Analyses Require Import coalesce.CoalescedLaunch coalesce.CoalescedReleaseSimulation coalesce.CoalescedMappedEvents coalesce.CoalescedEventTransport.
From Kcert.Analyses Require Import coalesce.CoalescedOwnerMapping.
From Kcert.Forms.coalesce_workgroups Require Import CoalescedReleaseTraceBatch CoalescedPublicationMapping CoalescedReleaseTrace CoalescedTraceAlignment CoalescedTraceOrdering.
From Kcert.Test.ir Require Import CoalescedExecutionRegression CoalescedFrontierRegression.
Import ListNotations.
Open Scope Z_scope.
Definition publication_waiting_source:=match run_trace(execution_round 8)execution_source with Returned(state,_)=>state|_=>execution_source end.
Definition publication_waiting_target:=match run_trace(execution_round 15)execution_target with Returned(state,_)=>state|_=>execution_target end.
Definition publication_token:barrier_occurrence:={|occurrence_site:=7;occurrence_loops:=[];occurrence_generation:=0|}.
Definition publication_old block:=coalesced_block_publication publication_token(collective_threads publication_waiting_source)block.
Definition publication_new:=coalesced_block_publication publication_token(collective_threads publication_waiting_target)0.
Definition publication_events schedule state:=match run_trace schedule state with Returned(_,events)=>Some events|_=>None end.
Definition publication_blocks events:=flat_map(fun event=>match event with PublicationEvent p=>[publication_block p]|_=>[]end)events.
Definition publication_context:=launch_participant_context(coalesced_launch 3 execution_shape)4.
Example publication_actual_source_releases:
 publication_events[ReleaseBlock 0;ReleaseBlock 2;ReleaseBlock 4]publication_waiting_source=
 Some(map(fun block=>PublicationEvent(publication_old block))[0%N;1%N;2%N]).
Proof. vm_compute;reflexivity. Qed.
Example publication_actual_candidate_release:
 publication_events[ReleaseBlock 0]publication_waiting_target=Some[PublicationEvent publication_new].
Proof. vm_compute;reflexivity. Qed.
Example publication_reverse_logical_batch:
 match publication_events[ReleaseBlock 4;ReleaseBlock 2;ReleaseBlock 0]publication_waiting_source with
 Some events=>publication_blocks events|None=>[]end=[2%N;1%N;0%N].
Proof. vm_compute;reflexivity. Qed.
Example publication_second_physical_block:
 match publication_events[ReleaseBlock 6]publication_waiting_target with Some events=>publication_blocks events|None=>[]end=[1%N].
Proof. vm_compute;reflexivity. Qed.
Example publication_source_participants:
 publication_participants(publication_old 1)=[{|context_block:=1;context_thread:=0|};{|context_block:=1;context_thread:=1|}].
Proof. vm_compute;reflexivity. Qed.
Example publication_candidate_participants:
 publication_participants publication_new=map(fun thread=>{|context_block:=0;context_thread:=thread|})[0%N;1%N;2%N;3%N;4%N;5%N].
Proof. vm_compute;reflexivity. Qed.
Example publication_owner_mapping_actual:
 coalesced_owner_mapping a100_launch_limits 3 execution_shape{|context_block:=1;context_thread:=1|}{|context_block:=0;context_thread:=4|}.
Proof.
 exists publication_context;split;[reflexivity|];split.
 - apply check_launch_context_sound;vm_compute;reflexivity.
 - split;vm_compute;reflexivity.
Qed.
Lemma publication_actual_mapping:forall block,In block[0%N;1%N;2%N]->
 coalesced_publication_mapping a100_launch_limits 3 execution_shape(publication_old block)publication_new.
Proof.
 intros block Member.
 change(coalesced_publication_mapping a100_launch_limits 3 execution_shape(publication_old block)
 (release_publication(hd {|collective_thread:={|thread_context:=publication_context;thread_state:=ThreadFinished|};collective_generation:=0;collective_wait:=None|}
 (collective_threads publication_waiting_target)) {|wait_occurrence:=publication_token;wait_resume:=ThreadFinished|}(collective_threads publication_waiting_target))).
 eapply coalesced_release_publication_mapping with(state:=publication_waiting_target).
 - constructor;vm_compute;reflexivity.
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
 - reflexivity.
 - destruct Member as[Same|[Same|[Same|Impossible]]];[subst block|subst block|subst block|contradiction];vm_compute;reflexivity.
Qed.
Example publication_actual_release_fragment:
 coalesced_release_trace_fragment a100_launch_limits 3 execution_shape
 [ReleaseBlock 0;ReleaseBlock 2;ReleaseBlock 4](map(fun block=>PublicationEvent(publication_old block))[0%N;1%N;2%N])[PublicationEvent publication_new].
Proof.
 exists 0%N,(map publication_old[0%N;1%N;2%N]),publication_new;split;[reflexivity|];split;[reflexivity|];split;[reflexivity|];split;[reflexivity|];split;[reflexivity|].
 apply Forall_forall;intros old Member;apply in_map_iff in Member as[block[Old Member]];subst old;apply publication_actual_mapping;exact Member.
Qed.
Example publication_actual_trace_alignment:
 coalesced_trace_alignment a100_launch_limits 3 execution_shape[][]
 (map(fun block=>PublicationEvent(publication_old block))[0%N;1%N;2%N])[PublicationEvent publication_new].
Proof. eapply coalesced_release_fragment_alignment;exact publication_actual_release_fragment. Qed.
Example publication_orders_actual_mapped_load:
 publication_orders publication_new(transport_new_event 42 ReadAccess 42)(transport_new_event 42 ReadAccess 42).
Proof.
 eapply coalesced_publication_orders_transport with(limits:=a100_launch_limits)(groups:=3)(original:=execution_shape)
 (old:=publication_old 1)(a:=transport_old_event 42 ReadAccess 42)(b:=transport_old_event 42 ReadAccess 42).
 - apply publication_actual_mapping;cbn;auto.
 - exact publication_owner_mapping_actual.
 - exact publication_owner_mapping_actual.
 - vm_compute;repeat split;auto.
Qed.
Example publication_wrong_occurrence_rejected:
 ~coalesced_publication_mapping a100_launch_limits 3 execution_shape
 {|publication_block:=0;publication_occurrence:={|occurrence_site:=7;occurrence_loops:=[];occurrence_generation:=1|};publication_participants:=[]|}publication_new.
Proof. intros[Occurrence Rest];discriminate Occurrence. Qed.
Example publication_wrong_parent_rejected:
 ~coalesced_publication_mapping a100_launch_limits 3 execution_shape(publication_old 3)publication_new.
Proof. intros[Occurrence[Parent Rest]];discriminate Parent. Qed.
Example publication_incomplete_candidate_release_refused:
 match publication_events[ReleaseBlock 0]execution_target with None=>true|Some _=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example publication_sibling_waits_survive:
 match run_barrier_schedule[ReleaseBlock 0]publication_waiting_target with Returned(state)=>
 forallb(fun thread=>match collective_wait thread with Some _=>true|None=>false end)(block_participants 1(collective_threads state))|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.

Definition publication_store_old:=transport_event {|context_block:=1;context_thread:=0|}1 2 1 42 WriteAccess 23.
Definition publication_store_new:=transport_event {|context_block:=0;context_thread:=1|}0 6 4 42 WriteAccess 23.
Definition publication_source_order_trace:=MemoryEvent publication_store_old::
 map(fun block=>PublicationEvent(publication_old block))[0%N;1%N;2%N]++[MemoryEvent(transport_old_event 42 ReadAccess 42)].
Definition publication_target_order_trace:=[MemoryEvent publication_store_new;PublicationEvent publication_new;MemoryEvent(transport_new_event 42 ReadAccess 42)].
Example publication_store_mapping:
 coalesced_event_mapping 3[][transport_key]publication_store_old publication_store_new.
Proof.
 right;exists transport_key,1;split;[cbn;auto|];split;[reflexivity|].
 unfold coalesced_word_event;repeat split;vm_compute;reflexivity.
Qed.
Example publication_store_owner_mapping:
 coalesced_owner_mapping a100_launch_limits 3 execution_shape(event_owner publication_store_old)(event_owner publication_store_new).
Proof.
 exists(launch_participant_context(coalesced_launch 3 execution_shape)1);split;[reflexivity|];split.
 - apply check_launch_context_sound;vm_compute;reflexivity.
 - split;vm_compute;reflexivity.
Qed.
Example publication_conflict_has_distinct_owners:
 byte_conflictb publication_store_new(transport_new_event 42 ReadAccess 42)=true /\
 event_owner publication_store_new<>event_owner(transport_new_event 42 ReadAccess 42).
Proof. split;[vm_compute;reflexivity|discriminate]. Qed.
Example publication_order_trace_alignment:
 coalesced_trace_alignment a100_launch_limits 3 execution_shape[][transport_key]publication_source_order_trace publication_target_order_trace.
Proof.
 apply CoalescedAlignedMemory;[exact publication_store_mapping|exact publication_store_owner_mapping|].
 apply CoalescedAlignedPublication with(old:=map publication_old[0%N;1%N;2%N]);[reflexivity| |].
 - apply Forall_forall;intros old Member;apply in_map_iff in Member as[block[Old Member]];subst old;apply publication_actual_mapping;exact Member.
 - apply CoalescedAlignedMemory;[exact transport_integer_load_event|exact publication_owner_mapping_actual|constructor].
Qed.
Example publication_general_order_transport:
 phase_ordered_trace publication_target_order_trace.
Proof.
 eapply coalesced_phase_trace_order_transport with(limits:=a100_launch_limits)(groups:=3)(original:=execution_shape)(callers:=[])(keys:=[transport_key])(iw:=Index64)(cfg:=transport_cfg)
 (old_memory:=transport_old 42)(new_memory:=transport_new 42)(old:=publication_source_order_trace).
 - constructor;vm_compute;reflexivity.
 - exact transport_layout.
 - exact transport_new_disjoint.
 - exact publication_order_trace_alignment.
 - apply check_trace_accesses_spec;vm_compute;reflexivity.
 - apply check_trace_accesses_spec;vm_compute;reflexivity.
 - unfold phase_ordered_trace;apply check_no_unordered_conflict_direct;vm_compute;reflexivity.
Qed.
Example publication_missing_barrier_rejects_conflict:
 check_no_unordered_conflict[MemoryEvent publication_store_new;MemoryEvent(transport_new_event 42 ReadAccess 42)]=false.
Proof. vm_compute;reflexivity. Qed.
