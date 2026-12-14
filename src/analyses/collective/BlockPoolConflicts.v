(** * Whole-pool independence for owned one-output blocks.
    Input/output allocation separation is retained from the original caller
    contract. Each released block has one physical lane-zero observer. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory AccessEvents LaunchContext ThreadStep Interleaving Barrier Trace
  Ordering OperationalCommutation BlockCommutation OperationalFork OwnershipFrontier.
From Kcert.Analyses Require Import base.InputFacts collective.BlockPhaseConflicts collective.SingleBarrierCollective.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Definition input_read_event inputs event := global_read_event event /\ In(event_allocation event)inputs.
Definition block_output_event output (slot:N->Z) event :=
  event_domain event=GlobalDomain /\ event_mode event=WriteAccess /\ event_allocation event=output /\
  event_width event=owned_output_storage /\ event_offset event=owned_output_bytes*slot(context_block(event_owner event)).
Definition block_scratch_read_event event :=
  event_domain event=WorkgroupDomain(context_block(event_owner event)) /\ event_mode event=ReadAccess.
Definition owned_block_pre_event inputs event :=input_read_event inputs event \/dense_lane_publication_event event.
Definition owned_block_post_event inputs output slot event :=
  context_thread(event_owner event)=0%N /\
  (input_read_event inputs event \/block_scratch_read_event event \/block_output_event output slot event).
Definition owned_block_publication_event inputs output slot seen event :=
  if single_barrier_released(context_block(event_owner event))seen
  then owned_block_post_event inputs output slot event else owned_block_pre_event inputs event.
Definition owned_block_pool_event inputs output slot state event :=
  owned_block_publication_event inputs output slot (collective_publications state) event.
Lemma input_output_events_separated : forall iw cfg memory inputs output slot first second,
  allocations_disjoint memory ->~In output inputs ->event_valid iw cfg memory first ->event_valid iw cfg memory second ->
  input_read_event inputs first ->block_output_event output slot second ->~byte_conflict first second.
Proof.
  intros iw cfg memory inputs output slot first second Disjoint Separate First Second [_ Input] [_ [_ [Output _]]].
  eapply separated_allocation_events_do_not_conflict;[exact Disjoint| | | ];
    try(eapply valid_event_within_memory;eassumption).
  intros Equal;apply Separate;rewrite <-Output,<-Equal;exact Input.
Qed.
Lemma different_block_output_events_separated : forall iw cfg memory output slot first second,
  (forall a b,slot a=slot b ->a=b) ->event_valid iw cfg memory first ->event_valid iw cfg memory second ->
  block_output_event output slot first ->block_output_event output slot second ->
  context_block(event_owner first)<>context_block(event_owner second) ->~byte_conflict first second.
Proof.
  intros iw cfg memory output slot first second Injective First Second [_[_[AllocA[WidthA OffsetA]]]]
    [_[_[AllocB[WidthB OffsetB]]]] Blocks.
  pose proof(same_allocation_events_same_base _ _ _ _ _ First Second ltac:(congruence))as Base.
  assert(Slots:slot(context_block(event_owner first))<>slot(context_block(event_owner second)))by(intros E;apply Blocks;apply Injective;exact E).
  intros[_[[Before After]_]];unfold event_end,event_address in Before,After;
    rewrite WidthB,OffsetA,OffsetB,Base in Before;
    rewrite WidthA,OffsetA,OffsetB,Base in After;unfold owned_output_storage,owned_output_bytes in *;destruct owned_output_format;cbn[storage_representation floating_bytes storage_bytes]in *;lia.
Qed.
Theorem distinct_owned_block_pre_events_nonconflicting : forall iw cfg memory inputs first second,
  allocations_disjoint memory ->event_valid iw cfg memory first ->event_valid iw cfg memory second ->
  owned_block_pre_event inputs first ->owned_block_pre_event inputs second ->event_owner first<>event_owner second ->~byte_conflict first second.
Proof.
  intros iw cfg memory inputs first second Disjoint First Second [ReadA|DenseA][ReadB|DenseB]Owners;
    eapply distinct_pre_block_events_do_not_conflict;try eassumption;
    unfold pre_block_phase_event;first[ left;exact(proj1 ReadA)|right;exact DenseA|left;exact(proj1 ReadB)|right;exact DenseB].
Qed.
Theorem different_owned_block_pre_post_events_nonconflicting : forall iw cfg memory inputs output slot first second,
  allocations_disjoint memory ->~In output inputs ->event_valid iw cfg memory first ->event_valid iw cfg memory second ->
  owned_block_pre_event inputs first ->owned_block_post_event inputs output slot second ->
  context_block(event_owner first)<>context_block(event_owner second) ->~byte_conflict first second.
Proof.
  intros iw cfg memory inputs output slot first second Disjoint Separate First Second [Input|Dense][_ [Read|[Scratch|Output]]]Blocks.
  - eapply reads_do_not_conflict;[exact(proj2(proj1 Input))|exact(proj2(proj1 Read))].
  - destruct Input as [[Global _]_],Scratch as [Shared _];intros[Domain _];congruence.
  - eapply input_output_events_separated;eassumption.
  - destruct Dense as [Shared _],Read as [[Global _]_];intros[Domain _];congruence.
  - destruct Dense as [Shared _],Scratch as [Other _];intros[Domain _];apply Blocks;congruence.
  - destruct Dense as [Shared _],Output as [Global _];intros[Domain _];congruence.
Qed.
Theorem distinct_owned_block_post_events_nonconflicting : forall iw cfg memory inputs output slot first second,
  allocations_disjoint memory ->~In output inputs ->(forall a b,slot a=slot b ->a=b) ->
  event_valid iw cfg memory first ->event_valid iw cfg memory second ->
  owned_block_post_event inputs output slot first ->owned_block_post_event inputs output slot second ->
  event_owner first<>event_owner second ->~byte_conflict first second.
Proof.
  intros iw cfg memory inputs output slot first second Disjoint Separate Injective First Second
    [LaneA [ReadA|[ScratchA|OutputA]]][LaneB[ReadB|[ScratchB|OutputB]]]Owners.
  all:assert(Blocks:context_block(event_owner first)<>context_block(event_owner second))by
    (intros E;apply Owners;destruct(event_owner first),(event_owner second);cbn in *;congruence).
  - eapply reads_do_not_conflict;[exact(proj2(proj1 ReadA))|exact(proj2(proj1 ReadB))].
  - eapply reads_do_not_conflict;[exact(proj2(proj1 ReadA))|exact(proj2 ScratchB)].
  - eapply input_output_events_separated;eassumption.
  - eapply reads_do_not_conflict;[exact(proj2 ScratchA)|exact(proj2(proj1 ReadB))].
  - eapply reads_do_not_conflict;[exact(proj2 ScratchA)|exact(proj2 ScratchB)].
  - destruct ScratchA as [Shared _],OutputB as [Global _];intros[Domain _];congruence.
  - intros Conflict;apply(input_output_events_separated iw cfg memory inputs output slot second first
      Disjoint Separate Second First ReadB OutputA);apply byte_conflict_symmetric;exact Conflict.
  - destruct OutputA as [Global _],ScratchB as [Shared _];intros[Domain _];congruence.
  - eapply different_block_output_events_separated;eassumption.
Qed.
Theorem owned_block_pool_events_nonconflicting : forall iw cfg memory inputs output slot state first second,
  allocations_disjoint memory ->~In output inputs ->(forall a b,slot a=slot b ->a=b) ->
  event_valid iw cfg memory first ->event_valid iw cfg memory second ->
  owned_block_pool_event inputs output slot state first ->owned_block_pool_event inputs output slot state second ->
  event_owner first<>event_owner second ->~byte_conflict first second.
Proof.
  intros iw cfg memory inputs output slot state first second Disjoint Separate Injective First Second A B Owners.
  unfold owned_block_pool_event,owned_block_publication_event in A,B.
  destruct(single_barrier_released(context_block(event_owner first))(collective_publications state))eqn:PhaseA;
    destruct(single_barrier_released(context_block(event_owner second))(collective_publications state))eqn:PhaseB.
  - eapply distinct_owned_block_post_events_nonconflicting;eassumption.
  - intros Conflict;apply(different_owned_block_pre_post_events_nonconflicting iw cfg memory inputs output slot second first
      Disjoint Separate Second First B A).
    + intros Equal;rewrite Equal,PhaseA in PhaseB;discriminate.
    + apply byte_conflict_symmetric;exact Conflict.
  - eapply different_owned_block_pre_post_events_nonconflicting;try eassumption.
    intros Equal;rewrite Equal,PhaseB in PhaseA;discriminate.
  - eapply distinct_owned_block_pre_events_nonconflicting;eassumption.
Qed.
Theorem actual_owned_block_pool_frontier_independent : forall state inputs output slot,
  collective_valid state ->allocations_disjoint(collective_memory state) ->~In output inputs ->
  (forall a b,slot a=slot b ->a=b) ->
  (forall index next events event,traced_action(AdvanceThread index)state=Returned(next,events) ->In(MemoryEvent event)events ->
    owned_block_pool_event inputs output slot state event) ->frontier_nonconflicting state.
Proof.
  intros state inputs output slot Valid Disjoint Separate Injective Shape first second left right first_events second_events Different First Second a b MemberA MemberB.
  destruct(advance_event_owner _ _ _ _ _ First MemberA)as [ta[At OwnerA]].
  destruct(advance_event_owner _ _ _ _ _ Second MemberB)as [tb[Bt OwnerB]].
  eapply owned_block_pool_events_nonconflicting with
    (iw:=launch_index_width(settings_limits(collective_settings state)))
    (cfg:=settings_memory(collective_settings state))(memory:=collective_memory state);try eassumption.
  - exact(actual_advance_event_valid _ _ _ _ _ First MemberA).
  - exact(actual_advance_event_valid _ _ _ _ _ Second MemberB).
  - exact(Shape _ _ _ _ First MemberA).
  - exact(Shape _ _ _ _ Second MemberB).
  - rewrite OwnerA,OwnerB;eapply collective_index_owners_distinct;eassumption.
Qed.

End OutputProfile.
