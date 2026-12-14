(** An actual constructed ordinary prefix and its separate barrier arrival
    produce exact partial/flag claims for canonical capacity assembly. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR ExecutionOutcome.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory Memref MemoryTotality LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace AddressBinding.
From Kcert.Analyses Require Import collective.CollectivePostReplay publication.BlockWordPublication publication.OwnedPublicationValueFrames publication.WaitingPublishedWords.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
From Kcert.Analyses Require Import publication.OwnedPublicationEventScope vector.LanePublicationControl boolean.CheckedBooleanPoolTransfer.
From Kcert.Analyses Require Import collective.OrdinaryBarrierArrival.
Import ListNotations.
Definition canonical_boolean_word_claims owner partial flag raw valid:=
 [{|published_claim_owner:=owner;published_claim_allocation:=view_allocation partial;published_claim_raw:=raw|};
  {|published_claim_owner:=owner;published_claim_allocation:=view_allocation flag;published_claim_raw:=valid|}].
Theorem actual_boolean_prefix_arrives_with_exact_claims:forall settings capabilities physical generation control memory syntax_barrier post env final_memory state index partial flag extent raw valid,
 check_bound_launch_context(settings_limits settings)(settings_shape settings)physical=Returned tt->barrier_capabilities_check capabilities=true->barrier_declaration_check syntax_barrier=true->
 collective_settings state=settings->collective_capabilities state=capabilities->collective_memory state=memory->
 nth_error(collective_threads state)index=Some(nonwaiting_thread physical generation control)->
 dense_owned_word_access(launch_index_width(settings_limits settings))(settings_memory settings)(physical_access_context physical)memory partial extent->
 dense_owned_word_access(launch_index_width(settings_limits settings))(settings_memory settings)(physical_access_context physical)memory flag extent->
 view_space partial=WorkgroupSpace->view_space flag=WorkgroupSpace->
 thread_execution(launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)physical)control memory
 (publication_barrier_control syntax_barrier post env)final_memory->
 initialized_word(settings_memory settings)final_memory(view_allocation partial)(4*Z.of_N(context_thread(physical_access_context physical)))raw->
 initialized_word(settings_memory settings)final_memory(view_allocation flag)(4*Z.of_N(context_thread(physical_access_context physical)))valid->
 exists prefix events,
 let waiting:=with_collective state(replace_collective index(arrived_ordinary_thread physical generation ReturnExit[]syntax_barrier post env FinishThread)(collective_threads state))final_memory(collective_publications state)in
 run_trace(prefix++[AdvanceThread index])state=Returned(waiting,events) /\
 exact_waiting_word_pool(settings_memory settings)(canonical_boolean_word_claims(physical_access_context physical)partial flag raw valid)waiting /\
 (forall other,other<>index->nth_error(collective_threads waiting)other=nth_error(collective_threads state)other).
Proof.
 intros settings capabilities physical generation control memory syntax_barrier post env final_memory state index partial flag extent raw valid Context Capabilities Declaration Settings StateCapabilities Memory Selected PartialDense FlagDense PartialSpace FlagSpace Prefix PartialWord FlagWord.
 destruct(actual_ordinary_prefix_and_barrier_arrival settings capabilities physical generation control memory ReturnExit[]syntax_barrier post env FinishThread final_memory state index
 Context Capabilities Declaration Settings StateCapabilities Memory Selected Prefix)as[prefix[events[Before[Arrival Run]]]].
 set(waiting:=with_collective state(replace_collective index(arrived_ordinary_thread physical generation ReturnExit[]syntax_barrier post env FinishThread)(collective_threads state))final_memory(collective_publications state)).
 assert(At:nth_error(collective_threads waiting)index=Some(arrived_ordinary_thread physical generation ReturnExit[]syntax_barrier post env FinishThread)).
 { unfold waiting;cbn[with_collective collective_threads];eapply replace_collective_selected;exact Selected. }
 assert(Header:memory_headers_equal memory final_memory).
 { rewrite <-Memory;eapply reference_trace_headers_equal;exact(run_trace_reference_memory _ _ _ _ Run). }
 destruct(dense_workgroup_access_allocation _ _ _ _ _ _ PartialDense PartialSpace)as[partial_allocation[PartialKnown PartialDomain]].
 destruct(dense_workgroup_access_allocation _ _ _ _ _ _ FlagDense FlagSpace)as[flag_allocation[FlagKnown FlagDomain]].
 destruct(headers_preserve_known_domain _ _ _ _ _ Header PartialKnown PartialDomain)as[partial_final[PartialFinal PartialFinalDomain]].
 destruct(headers_preserve_known_domain _ _ _ _ _ Header FlagKnown FlagDomain)as[flag_final[FlagFinal FlagFinalDomain]].
 exists prefix,events;split;[exact Run|];split.
 - unfold canonical_boolean_word_claims;constructor;[|constructor;[|constructor]].
   + eapply exact_waiting_claim_from_actual_arrival;[exact At|reflexivity|reflexivity|exact PartialFinal|exact PartialFinalDomain|exact PartialWord].
   + eapply exact_waiting_claim_from_actual_arrival;[exact At|reflexivity|reflexivity|exact FlagFinal|exact FlagFinalDomain|exact FlagWord].
 - intros other Different;unfold waiting;cbn[with_collective collective_threads];apply replace_collective_frame;exact Different.
Qed.
