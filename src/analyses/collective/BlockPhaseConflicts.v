(** * Actual dense lane publication and single-leader frontier independence. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory AddressBinding MemoryTotality AccessEvents LaunchContext ThreadStep Interleaving Barrier Trace
  Ordering OperationalCommutation BlockCommutation OperationalFork OwnershipFrontier.
From Kcert.Analyses Require Import base.InputFacts.
Import ListNotations.
Open Scope Z_scope.
Definition global_read_event event := event_domain event=GlobalDomain /\event_mode event=ReadAccess.
Definition dense_lane_publication_event event := event_domain event=WorkgroupDomain(context_block(event_owner event)) /\
  event_mode event=WriteAccess /\event_width event=Store32 /\event_offset event=4*Z.of_N(context_thread(event_owner event)).
Definition pre_block_phase_event event :=global_read_event event \/dense_lane_publication_event event.
Lemma valid_event_within_memory : forall iw cfg memory event,event_valid iw cfg memory event ->event_within_memory memory event.
Proof.
  intros iw cfg memory event [allocation[Lookup[Domain[Base[Valid[Access _]]]]]].
  destruct Access as [Live[Visible[Permission[Lower[Upper _]]]]];exists allocation;repeat split;assumption.
Qed.
Lemma same_allocation_events_same_base : forall iw cfg memory first second,
  event_valid iw cfg memory first ->event_valid iw cfg memory second ->event_allocation first=event_allocation second ->
  event_base first=event_base second.
Proof.
  intros iw cfg memory first second [a[First[_[BaseA _]]]][b[Second[_[BaseB _]]]]Same.
  rewrite Same,Second in First;inversion First;subst;congruence.
Qed.
Theorem distinct_dense_lane_events_do_not_conflict : forall iw cfg memory first second,
  allocations_disjoint memory ->event_valid iw cfg memory first ->event_valid iw cfg memory second ->
  dense_lane_publication_event first ->dense_lane_publication_event second ->event_owner first<>event_owner second ->
  ~byte_conflict first second.
Proof.
  intros iw cfg memory first second Disjoint ValidFirst ValidSecond [DomainA[ModeA[WidthA OffsetA]]][DomainB[ModeB[WidthB OffsetB]]]Owners.
  destruct(Nat.eq_dec(event_allocation first)(event_allocation second))as [Same|Different].
  - pose proof(same_allocation_events_same_base _ _ _ _ _ ValidFirst ValidSecond Same)as Base.
    intros[Domain[Overlap Write]].
    assert(Blocks:context_block(event_owner first)=context_block(event_owner second))by congruence.
    assert(Threads:context_thread(event_owner first)<>context_thread(event_owner second)).
    { intros Equal;apply Owners;destruct(event_owner first), (event_owner second);cbn in *;congruence. }
    assert(Indices:Z.of_N(context_thread(event_owner first))<>Z.of_N(context_thread(event_owner second))).
    { intros Equal;apply Threads;apply N2Z.inj;exact Equal. }
    destruct Overlap as [Before After];unfold event_end,event_address in Before,After;
      rewrite ?WidthA,?WidthB,?OffsetA,?OffsetB,?Base in Before,After;rewrite WidthB in Before;rewrite WidthA in After;cbn [storage_bytes]in Before,After;lia.
  - eapply separated_allocation_events_do_not_conflict;[exact Disjoint|exact Different| |];eapply valid_event_within_memory;eassumption.
Qed.
Theorem distinct_pre_block_events_do_not_conflict : forall iw cfg memory first second,
  allocations_disjoint memory ->event_valid iw cfg memory first ->event_valid iw cfg memory second ->
  pre_block_phase_event first ->pre_block_phase_event second ->event_owner first<>event_owner second ->~byte_conflict first second.
Proof.
  intros iw cfg memory first second Disjoint First Second [ReadA|DenseA][ReadB|DenseB]Owners.
  - destruct ReadA as [_ A],ReadB as [_ B];eapply reads_do_not_conflict;eassumption.
  - destruct ReadA as [Global _],DenseB as [Shared _];intros[Domain _];congruence.
  - destruct DenseA as [Shared _],ReadB as [Global _];intros[Domain _];congruence.
  - eapply distinct_dense_lane_events_do_not_conflict;eassumption.
Qed.
Lemma actual_advance_event_valid : forall index state next events access,
  traced_action(AdvanceThread index)state=Returned(next,events) ->In(MemoryEvent access)events ->
  event_valid(launch_index_width(settings_limits(collective_settings state)))(settings_memory(collective_settings state))(collective_memory state)access.
Proof.
  intros index state next events access Advanced Member.
  destruct(traced_advance_origin _ _ _ _ Advanced)as [thread[after[memory[observation[At[Step[Access[Next Events]]]]]]]].
  rewrite Events in Member;destruct observation as [recorded|];cbn in Member;[|contradiction].
  destruct Member as [Same|Empty];[inversion Same;subst recorded|contradiction].
  exact(proj1(thread_access_valid _ _ _ _ _ _ Access)).
Qed.
Theorem pre_block_phase_frontier_independent : forall state,
  collective_valid state ->allocations_disjoint(collective_memory state) ->
  (forall index next events event,traced_action(AdvanceThread index)state=Returned(next,events) ->In(MemoryEvent event)events ->pre_block_phase_event event) ->
  frontier_nonconflicting state.
Proof.
  intros state Valid Disjoint Shape first second left right first_events second_events Different First Second a b MemberA MemberB.
  destruct(advance_event_owner _ _ _ _ _ First MemberA)as [ta[At OwnerA]].
  destruct(advance_event_owner _ _ _ _ _ Second MemberB)as [tb[Bt OwnerB]].
  eapply distinct_pre_block_events_do_not_conflict with
    (iw:=launch_index_width(settings_limits(collective_settings state)))
    (cfg:=settings_memory(collective_settings state))(memory:=collective_memory state).
  - exact Disjoint.
  - exact(actual_advance_event_valid _ _ _ _ _ First MemberA).
  - exact(actual_advance_event_valid _ _ _ _ _ Second MemberB).
  - exact(Shape _ _ _ _ First MemberA).
  - exact(Shape _ _ _ _ Second MemberB).
  - rewrite OwnerA,OwnerB;eapply collective_index_owners_distinct;eassumption.
Qed.
Theorem sole_leader_frontier_independent : forall state leader,
  collective_valid state ->
  (forall index next events event,traced_action(AdvanceThread index)state=Returned(next,events) ->In(MemoryEvent event)events ->event_owner event=leader) ->
  frontier_nonconflicting state.
Proof.
  intros state leader Valid Sole first second left right first_events second_events Different First Second a b MemberA MemberB Conflict.
  destruct(advance_event_owner _ _ _ _ _ First MemberA)as [ta[At OwnerA]].
  destruct(advance_event_owner _ _ _ _ _ Second MemberB)as [tb[Bt OwnerB]].
  pose proof(collective_index_owners_distinct _ _ _ _ _ Valid At Bt Different)as Owners.
  apply Owners;rewrite <-OwnerA,<-OwnerB,(Sole _ _ _ _ First MemberA),(Sole _ _ _ _ Second MemberB);reflexivity.
Qed.
