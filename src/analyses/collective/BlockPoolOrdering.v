(** * Every interleaving records the publication between scratch phases.
    The event shape is supplied by the checked generated protocol; publication
    participants and history are derived from the actual collective machine. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier AccessEvents Trace Ordering PhaseAdmission
  Progress OperationalCommutation BlockCommutation OwnershipFrontier TraceAdmission.
From Kcert.Analyses Require Import collective.BlockPhaseConflicts collective.SingleBarrierCollective collective.BlockPoolConflicts.
Import ListNotations.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Lemma released_member : forall block seen,
  single_barrier_released block seen=true <->exists p,In p seen /\publication_block p=block.
Proof.
  intros block seen;unfold single_barrier_released;rewrite existsb_exists;split.
  - intros[p[Member Equal]];apply N.eqb_eq in Equal;exists p;auto.
  - intros[p[Member Equal]];exists p;split;[exact Member|apply N.eqb_eq;exact Equal].
Qed.
Lemma released_append : forall block first second,
  single_barrier_released block(first++second)=single_barrier_released block first||single_barrier_released block second.
Proof. intros;unfold single_barrier_released;apply existsb_app. Qed.
Lemma released_absent_member : forall block seen p,
  single_barrier_released block seen=false ->In p seen ->publication_block p<>block.
Proof. intros block seen p Absent Member Equal;assert(single_barrier_released block seen=true)by(apply released_member;exists p;auto);congruence. Qed.
Lemma released_prefix_monotone : forall seen trace i j block,
  (i<=j)%nat ->single_barrier_released block(seen++publications(firstn i trace))=true ->
  single_barrier_released block(seen++publications(firstn j trace))=true.
Proof.
  intros seen trace i j block Range Released;apply released_member in Released as [p[Member Equal]];apply released_member;exists p;split;[|exact Equal].
  apply in_app_or in Member as [Member|Member];apply in_or_app;[left;exact Member|right].
  destruct(publications_firstn_witness _ _ _ Member)as [k[Less At]];eapply (publications_firstn_complete j trace k p);[lia|exact At].
Qed.
Lemma release_between_memory_positions : forall seen trace i j first second,
  (i<j)%nat ->nth_error trace i=Some(MemoryEvent first) ->nth_error trace j=Some(MemoryEvent second) ->
  context_block(event_owner first)=context_block(event_owner second) ->
  single_barrier_released(context_block(event_owner first))(seen++publications(firstn i trace))=false ->
  single_barrier_released(context_block(event_owner second))(seen++publications(firstn j trace))=true ->
  exists k p,(i<k<j)%nat /\nth_error trace k=Some(PublicationEvent p) /\publication_block p=context_block(event_owner first).
Proof.
  intros seen trace i j first second Range First Second Block Absent Released.
  apply released_member in Released as [p[Member Equal]];rewrite <-Block in Equal.
  apply in_app_or in Member as [Member|Member].
  - exfalso;eapply released_absent_member;[exact Absent|apply in_or_app;left;exact Member|exact Equal].
  - destruct(publications_firstn_witness _ _ _ Member)as [k[Less At]].
    assert(Before:~(k<i)%nat).
    { intros Before;eapply released_absent_member;[exact Absent|apply in_or_app;right;eapply (publications_firstn_complete i trace k p);[exact Before|exact At]|exact Equal]. }
    assert(Different:k<>i)by(intros Same;subst k;rewrite First in At;discriminate).
    exists k,p;split;[lia|];split;assumption.
Qed.
Inductive owned_block_protocol_trace inputs output slot owners: list barrier_publication->list machine_event->Prop :=
| OwnedProtocolEmpty:forall seen,owned_block_protocol_trace inputs output slot owners seen []
| OwnedProtocolMemory:forall seen event rest,
    In(event_owner event)owners ->owned_block_publication_event inputs output slot seen event ->
    owned_block_protocol_trace inputs output slot owners seen rest ->
    owned_block_protocol_trace inputs output slot owners seen(MemoryEvent event::rest)
| OwnedProtocolPublication:forall seen publication rest,
    (forall owner,In owner owners ->context_block owner=publication_block publication ->In owner(publication_participants publication)) ->
    owned_block_protocol_trace inputs output slot owners(publication::seen)rest ->
    owned_block_protocol_trace inputs output slot owners seen(PublicationEvent publication::rest).
Lemma protocol_later_memory_role : forall inputs output slot owners seen trace,
  owned_block_protocol_trace inputs output slot owners seen trace ->forall index event,
  nth_error trace index=Some(MemoryEvent event) ->In(event_owner event)owners /\
  owned_block_publication_event inputs output slot(seen++publications(firstn index trace))event.
Proof.
  intros inputs output slot owners seen trace Protocol;induction Protocol;intros[|index]other At;cbn in At;try discriminate.
  - inversion At;subst other;split;[exact H|];cbn [firstn publications];rewrite app_nil_r;exact H0.
  - exact(IHProtocol index other At).
  - destruct(IHProtocol index other At)as [Owner Role];split;[exact Owner|].
    unfold owned_block_publication_event in *;cbn [firstn publications].
    rewrite !released_append,single_barrier_released_cons in *.
    destruct(single_barrier_released(context_block(event_owner other))seen),
      (N.eqb(publication_block publication)(context_block(event_owner other))),
      (single_barrier_released(context_block(event_owner other))(publications(firstn index rest)));exact Role.
Qed.
Lemma protocol_publication_covers_owner : forall inputs output slot owners seen trace,
  owned_block_protocol_trace inputs output slot owners seen trace ->forall publication owner,
  In(PublicationEvent publication)trace ->In owner owners ->context_block owner=publication_block publication ->
  In owner(publication_participants publication).
Proof.
  intros inputs output slot owners seen trace Protocol;induction Protocol;intros actual owner Member Owner Block;cbn in Member;[contradiction| |].
  - destruct Member as [Same|Member];[discriminate|eapply IHProtocol;eassumption].
  - destruct Member as [Same|Member];[inversion Same;subst;apply H;assumption|eapply IHProtocol;eassumption].
Qed.
Theorem owned_block_protocol_trace_ordered : forall iw cfg memory inputs output slot owners seen trace,
  allocations_disjoint memory ->~In output inputs ->(forall a b,slot a=slot b ->a=b) ->
  trace_accesses_valid iw cfg memory trace ->owned_block_protocol_trace inputs output slot owners seen trace ->phase_ordered_trace trace.
Proof.
  intros iw cfg memory inputs output slot owners seen trace Disjoint Separate Injective Valid Protocol i j first second Range AtFirst AtSecond Conflict.
  destruct(protocol_later_memory_role _ _ _ _ _ _ Protocol _ _ AtFirst)as [OwnerFirst RoleFirst].
  destruct(protocol_later_memory_role _ _ _ _ _ _ Protocol _ _ AtSecond)as [OwnerSecond RoleSecond].
  assert(First:event_valid iw cfg memory first)by(exact(proj1(Forall_forall _ _)Valid _ (nth_error_In _ _ AtFirst))).
  assert(Second:event_valid iw cfg memory second)by(exact(proj1(Forall_forall _ _)Valid _ (nth_error_In _ _ AtSecond))).
  destruct(owner_eqb(event_owner first)(event_owner second))eqn:SameOwner.
  { apply owner_eqb_spec in SameOwner;eapply ProgramOrder;eassumption. }
  assert(Owners:event_owner first<>event_owner second).
  { intros Equal;pose proof(proj2(owner_eqb_spec _ _)Equal)as Same;congruence. }
  unfold owned_block_publication_event in RoleFirst,RoleSecond.
  destruct(single_barrier_released(context_block(event_owner first))(seen++publications(firstn i trace)))eqn:PhaseFirst;
    destruct(single_barrier_released(context_block(event_owner second))(seen++publications(firstn j trace)))eqn:PhaseSecond.
  - exfalso;exact(distinct_owned_block_post_events_nonconflicting iw cfg memory inputs output slot first second
      Disjoint Separate Injective First Second RoleFirst RoleSecond Owners Conflict).
  - destruct(N.eq_dec(context_block(event_owner first))(context_block(event_owner second)))as [Blocks|Blocks].
    + pose proof(released_prefix_monotone seen trace i j(context_block(event_owner first))ltac:(lia)PhaseFirst)as Later.
      rewrite Blocks,PhaseSecond in Later;discriminate.
    + exfalso;apply(different_owned_block_pre_post_events_nonconflicting iw cfg memory inputs output slot second first
        Disjoint Separate Second First RoleSecond RoleFirst ltac:(congruence));apply byte_conflict_symmetric;exact Conflict.
  - destruct(N.eq_dec(context_block(event_owner first))(context_block(event_owner second)))as [Blocks|Blocks].
    + destruct(release_between_memory_positions seen trace i j first second Range AtFirst AtSecond Blocks PhaseFirst PhaseSecond)
        as [k[p[Position[At PublicationBlock]]]].
      eapply BlockPublicationOrder with(k:=k)(p:=p);try eassumption.
      unfold publication_orders;split;[symmetry;exact PublicationBlock|];split;[congruence|];split;
        eapply protocol_publication_covers_owner;try eassumption;[eapply nth_error_In;exact At|congruence|eapply nth_error_In;exact At|congruence].
    + exfalso;exact(different_owned_block_pre_post_events_nonconflicting iw cfg memory inputs output slot first second
        Disjoint Separate First Second RoleFirst RoleSecond Blocks Conflict).
  - exfalso;exact(distinct_owned_block_pre_events_nonconflicting iw cfg memory inputs first second
      Disjoint First Second RoleFirst RoleSecond Owners Conflict).
Qed.

Lemma actual_traced_action_owner_pool : forall action state next events,
  traced_action action state=Returned(next,events) ->collective_owners(collective_threads next)=collective_owners(collective_threads state).
Proof.
  intros action state next events Step;pose proof(traced_action_erasure action state)as Erased;rewrite Step in Erased.
  assert(Actual:collective_action action state=Returned next)by(exact(eq_sym Erased)).
  destruct action;cbn [collective_action]in Actual.
  - destruct(advance_collective_local _ _ _ Actual)as [_[_[Contexts _]]];apply collective_owner_contexts;exact Contexts.
  - destruct(release_block_contexts_memory _ _ _ Actual)as [_[_[Contexts _]]];apply collective_owner_contexts;exact Contexts.
Qed.
Lemma actual_release_covers_owner_pool : forall thread wait threads owner,
  In owner(collective_owners threads) ->context_block owner=publication_block(release_publication thread wait threads) ->
  In owner(publication_participants(release_publication thread wait threads)).
Proof.
  intros thread wait threads owner Member Block;unfold release_publication in *;cbn [publication_block publication_participants]in *.
  unfold collective_owners,pool_owners in *;rewrite map_map in *.
  apply in_map_iff in Member as [peer[Owner Member]];apply in_map_iff;exists peer;split;[exact Owner|].
  apply filter_In;split;[exact Member|];apply N.eqb_eq;unfold block_of_thread;rewrite Owner;exact Block.
Qed.
Theorem actual_run_has_owned_block_protocol_trace : forall initial inputs output slot,
  (forall state,reachable_collective initial state ->forall index next events event,
    traced_action(AdvanceThread index)state=Returned(next,events) ->In(MemoryEvent event)events ->
    owned_block_pool_event inputs output slot state event) ->
  forall schedule state final events,reachable_collective initial state ->run_trace schedule state=Returned(final,events) ->
  owned_block_protocol_trace inputs output slot(collective_owners(collective_threads state))(collective_publications state)events.
Proof.
  intros initial inputs output slot Shape schedule;induction schedule as [|action schedule IH];intros state final events Reach Run;cbn [run_trace]in Run.
  - inversion Run;subst;constructor.
  - destruct(traced_action action state)as [[middle first]|reason| |reason|reason]eqn:First;cbn [bind_execution]in Run;try discriminate.
    destruct(run_trace schedule middle)as [[after later]|reason| |reason|reason]eqn:Later;cbn [bind_execution]in Run;try discriminate.
    inversion Run;subst final events;clear Run.
    assert(MiddleReach:reachable_collective initial middle)by(eapply ReachAction;eassumption).
    pose proof(IH middle after later MiddleReach Later)as Tail.
    rewrite(actual_traced_action_owner_pool _ _ _ _ First)in Tail.
    destruct action as [index|index].
    + destruct(traced_advance_origin _ _ _ _ First)as [thread[active[memory[observation[At[Step[Access[Next Events]]]]]]]].
      rewrite Next in Tail;cbn [with_collective collective_publications]in Tail;rewrite Events.
      destruct observation as [event|];cbn [observation_events app];[|exact Tail].
      apply OwnedProtocolMemory;[|exact(Shape state Reach index middle first event First ltac:(rewrite Events;left;reflexivity))|exact Tail].
      destruct(advance_event_owner _ _ _ _ _ First ltac:(rewrite Events;left;reflexivity))as [actual[Selected Owner]].
      rewrite Owner;unfold collective_owners,pool_owners;rewrite !map_map;apply in_map_iff;exists actual;split;[reflexivity|eapply nth_error_In;exact Selected].
    + destruct(traced_release_origin _ _ _ _ First)as [thread[wait[At[Wait[Guards[AllWait[Next Events]]]]]]].
      rewrite Next in Tail;cbn [released_state with_collective collective_publications]in Tail;rewrite Events;cbn [app].
      apply OwnedProtocolPublication;[apply actual_release_covers_owner_pool|exact Tail].
Qed.
Theorem every_actual_owned_block_run_is_ordered : forall initial inputs output slot,
  allocations_disjoint(collective_memory initial) ->~In output inputs ->(forall a b,slot a=slot b ->a=b) ->
  (forall state,reachable_collective initial state ->forall index next events event,
    traced_action(AdvanceThread index)state=Returned(next,events) ->In(MemoryEvent event)events ->
    owned_block_pool_event inputs output slot state event) ->
  forall schedule final events,run_trace schedule initial=Returned(final,events) ->phase_ordered_trace events.
Proof.
  intros initial inputs output slot Disjoint Separate Injective Shape schedule final events Run.
  eapply owned_block_protocol_trace_ordered;try eassumption.
  - exact(reference_trace_initial_accesses_valid _ _ _ _ _(run_trace_reference_memory _ _ _ _ Run)).
  - eapply actual_run_has_owned_block_protocol_trace;[exact Shape|apply ReachInitial|exact Run].
Qed.

End OutputProfile.
