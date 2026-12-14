(** One participant relation covers unfinished prefixes and shared continuations. *)
From Stdlib Require Import Lists.List Bool.Bool NArith.NArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace
 AccessEvents Ordering Progress CollectiveRank MemoryEquivalence OperationalConfluence OperationalCommutation BlockCommutation BlockAdvance.
From Kcert.Analyses Require Import prefix.InferredPrefixTrail prefix.InferredPrefixCursor scheduling.PendingOwnerQueue execution.PendingWriteFrame publication.PendingReleaseFrame collective.CollectivePostReplay collective.CollectivePoolExecution scheduling.ThreadFragmentContext collective.FragmentInternalProgress.
From Kcert.Analyses Require Import publication.InferredPublicationStep.
Import ListNotations.

Theorem inferred_trail_has_finite_cursor:forall parameters values owned root origin iw cfg context initial terminal events control,
 inferred_prefix_trail parameters values owned root origin iw cfg context initial terminal events control->
 exists count,inferred_prefix_cursor parameters values owned root origin iw cfg context initial terminal count control.
Proof.
 intros parameters values owned root origin iw cfg context initial terminal events control Trail;inversion Trail;subst.
 destruct(thread_execution_finite_steps _ _ _ _ _ _ _(observed_thread_path_execution _ _ _ _ _ _ _ _ H1))as[count Run].
 exists count;econstructor;eassumption.
Qed.
Theorem inferred_trail_to_live_boundary_is_live:forall parameters values owned root origin iw cfg context initial terminal events control,
 inferred_prefix_trail parameters values owned root origin iw cfg context initial terminal events control->
 terminal<>ThreadFinished->control<>ThreadFinished.
Proof.
 intros parameters values owned root origin iw cfg context initial terminal events control Trail Live Finished;subst control.
 inversion Trail;subst;destruct(observed_finished_path _ _ _ _ _ _ _ H1)as[Empty[End Same]];contradiction.
Qed.
Theorem inferred_trail_internal_before_boundary:forall parameters values owned root origin iw cfg context initial terminal events control,
 inferred_prefix_trail parameters values owned root origin iw cfg context initial terminal events control->
 terminal<>ThreadFinished->control<>terminal->fragment_internalb control=true.
Proof.
 intros parameters values owned root origin iw cfg context initial terminal events control Trail Live Different.
 destruct(fragment_internalb control)eqn:Internal;[reflexivity|].
 inversion Trail;subst;destruct(observed_prefix_boundary _ _ _ _ _ _ _ _ Live Internal H1)as[Empty Same];contradiction.
Qed.
Theorem inferred_trail_boundary_empty:forall parameters values owned root origin iw cfg context initial terminal events control,
 inferred_prefix_trail parameters values owned root origin iw cfg context initial terminal events control->
 terminal<>ThreadFinished->fragment_internalb control=false->events=[]/\control=terminal.
Proof.
 intros parameters values owned root origin iw cfg context initial terminal events control Trail Live Boundary.
 inversion Trail;subst;eapply observed_prefix_boundary;[exact Live|exact Boundary|exact H1].
Qed.

From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import execution.InferredReadWriteFrames memory.InferredWriteOrigins readonly.ReadonlyViewInference execution.IterationControl.

Section Participants.
Variable parameters:list(nat*runtime_type).
Variable values:list runtime_binding.
Variable owned:list nat.
Variable root:structured_region.
Variable origin:runtime_environment.
Variable settings:interleaving_settings.
Variable initial:byte_memory.
Let iw:=launch_index_width(settings_limits settings).
Let cfg:=settings_memory settings.
Definition participant_owner thread:=physical_access_context(thread_context(collective_thread thread)).
Inductive fused_launch_participant(pending:list byte_access_event):barrier_thread->barrier_thread->Prop:=
| FusedParticipantReady:forall thread,pending_owner_queue(participant_owner thread)pending=[]->
 fused_launch_participant pending thread thread
| FusedParticipantPrefix:forall context generation frame terminal control events,
 terminal<>ThreadFinished->
 inferred_prefix_trail parameters values owned root origin iw cfg(PhysicalContext(settings_limits settings)context)initial terminal events control->
 pending_owner_queue(physical_access_context context)pending=write_trail events->
 fragment_internalb terminal=false->generation=0%N->
 fused_launch_participant pending(nonwaiting_thread context generation(fragment_control frame terminal))(nonwaiting_thread context generation(fragment_control frame control)).
Definition fused_launch_pool pending source candidate:=Forall2(fused_launch_participant pending)source candidate.

Theorem fused_participant_pending_pair:forall pending source candidate,
 fused_launch_participant pending source candidate->pending_thread_pair source candidate.
Proof.
 intros pending source candidate Pair;destruct Pair;split;[reflexivity|left;reflexivity|reflexivity|right;split;reflexivity].
Qed.
Theorem fused_participant_finished:forall pending source candidate,
 fused_launch_participant pending source candidate->
 (thread_state(collective_thread source)=ThreadFinished<->thread_state(collective_thread candidate)=ThreadFinished).
Proof.
 intros pending source candidate Pair;destruct Pair;[reflexivity|].
 cbn[nonwaiting_thread collective_thread thread_state];rewrite !fragment_control_finished_iff;split;intro Finished;[contradiction|].
 exfalso;eapply inferred_trail_to_live_boundary_is_live;[exact H0|exact H|exact Finished].
Qed.
Theorem fused_participant_rebase_queue:forall pending remaining source candidate,
 fused_launch_participant pending source candidate->
 pending_owner_queue(participant_owner candidate)remaining=pending_owner_queue(participant_owner candidate)pending->
 fused_launch_participant remaining source candidate.
Proof.
 intros pending remaining source candidate Pair Queue;destruct Pair.
 - constructor;rewrite Queue;exact H.
 - econstructor;[exact H|exact H0| |exact H2|exact H3].
   change(pending_owner_queue(physical_access_context context)remaining=pending_owner_queue(physical_access_context context)pending)in Queue.
   rewrite Queue;exact H1.
Qed.
Theorem fused_participant_boundary_ready:forall pending context generation frame terminal control events,
 terminal<>ThreadFinished->fragment_internalb control=false->
 inferred_prefix_trail parameters values owned root origin iw cfg(PhysicalContext(settings_limits settings)context)initial terminal events control->
 pending_owner_queue(physical_access_context context)pending=write_trail events->
 fused_launch_participant pending(nonwaiting_thread context generation(fragment_control frame terminal))
  (nonwaiting_thread context generation(fragment_control frame control)).
Proof.
 intros pending context generation frame terminal control events Live Boundary Trail Queue.
 destruct(inferred_trail_boundary_empty _ _ _ _ _ _ _ _ _ _ _ _ Trail Live Boundary)as[Empty Equal].
 subst events control;constructor;exact Queue.
Qed.

Theorem fused_participant_prefix_advance:forall schema entries pending current ahead context generation frame terminal control events,
 input_contract_valid iw cfg(map snd parameters)schema values entries->parameter_environment parameters values origin->
 direct_read_view_parametersb parameters(region_read_view_ids root)=true->
 inferred_read_write_separationb parameters schema(region_read_view_ids root)(inferred_parameter_write_ids parameters root)=true->
 inferred_write_origin_checkb parameters owned root=true->caller_allocations_present entries initial->
 terminal<>ThreadFinished->control<>terminal->
 inferred_prefix_trail parameters values owned root origin iw cfg(PhysicalContext(settings_limits settings)context)initial terminal events control->
 inferred_prefix_memory root origin initial current->pending_write_frame iw cfg pending current ahead->
 pending_owner_queue(physical_access_context context)pending=write_trail events->
 (forall earlier event,In earlier pending->event_owner earlier<>physical_access_context context->
  In event(write_trail events)->~byte_conflict earlier event)->
 fragment_internalb terminal=false->generation=0%N->
 exists remaining next after observation,
 step_thread iw cfg(PhysicalContext(settings_limits settings)context)(fragment_control frame control)current=
  Returned(fragment_control frame next,after)/\
 thread_access iw cfg(PhysicalContext(settings_limits settings)context)(fragment_control frame control)current=Returned observation/\
 fused_launch_participant remaining(nonwaiting_thread context generation(fragment_control frame terminal))
  (nonwaiting_thread context generation(fragment_control frame next))/\
 inferred_prefix_memory root origin initial after/\pending_write_frame iw cfg remaining after ahead/\
 (forall other,other<>physical_access_context context->pending_owner_queue other remaining=pending_owner_queue other pending)/\incl remaining pending.
Proof.
 intros schema entries pending current ahead context generation frame terminal control events Contract Parameters Direct Separate Origin Caller
 Live Different Trail Memory Frame Queue Independent Boundary Generation.
 pose proof(inferred_trail_internal_before_boundary _ _ _ _ _ _ _ _ _ _ _ _ Trail Live Different)as Internal.
 destruct(inferred_prefix_trail_enabled parameters schema values entries owned root origin iw cfg
  (PhysicalContext(settings_limits settings)context)initial terminal Contract Parameters Direct Separate Origin Caller
  events control current Trail Different Memory)as[next[after[observation[rest[Step[Access[Events[Next Final]]]]]]]].
 destruct(inferred_publication_step_with_inclusion parameters schema values entries owned root origin iw cfg
  (PhysicalContext(settings_limits settings)context)initial terminal events control current next after observation pending ahead
  Contract Parameters Direct Separate Origin Caller Trail Different Memory Step Access Frame Queue
  ltac:(intros earlier event Member Other Observed Write;apply(Independent earlier event Member Other);
   rewrite Events,Observed;unfold write_trail;cbn[filter];rewrite Write;left;reflexivity))
  as[remaining[tail[Tail[After[Pending[Remaining[Others Included]]]]]]].
 exists remaining,next,after,observation;split.
 - rewrite(fragment_step _ _ _ _ _ _ Internal),Step;reflexivity.
 - split;[rewrite(fragment_access _ _ _ _ _ _ Internal);exact Access|];split.
   + econstructor;[exact Live|exact Tail|exact Remaining|exact Boundary|exact Generation].
   + split;[exact After|split;[exact Pending|split;[exact Others|exact Included]]].
Qed.
Theorem fused_pool_pending_pairs:forall pending source candidate,
 fused_launch_pool pending source candidate->pending_release_pool source candidate.
Proof.
 intros pending source candidate Pool;induction Pool;constructor;[eapply fused_participant_pending_pair;exact H|exact IHPool].
Qed.
Theorem fused_pool_source_member:forall pending source candidate original,
 fused_launch_pool pending source candidate->In original source->exists thread,
 In thread candidate/\fused_launch_participant pending original thread.
Proof.
 intros pending source candidate original Pool;induction Pool;intro Member;cbn in Member;[contradiction|].
 destruct Member as[<-|Member];[exists y;split;[left;reflexivity|exact H]|].
 destruct(IHPool Member)as[thread[Present Pair]];exists thread;split;[right;exact Present|exact Pair].
Qed.
Theorem fused_pool_lookup:forall pending source candidate index thread,
 fused_launch_pool pending source candidate->nth_error candidate index=Some thread->exists original,
 nth_error source index=Some original/\fused_launch_participant pending original thread.
Proof.
 intros pending source candidate index thread Pool;revert index thread;induction Pool;intros[|index]thread Selected;cbn in Selected;try discriminate.
 - injection Selected as <-;exists x;auto.
 - apply IHPool;exact Selected.
Qed.
Theorem fused_pool_nth_construct:forall pending source candidate,
 length source=length candidate->
 (forall index first second,nth_error source index=Some first->nth_error candidate index=Some second->
  fused_launch_participant pending first second)->fused_launch_pool pending source candidate.
Proof.
 intros pending source;induction source as[|first source IH];intros[|second candidate]Length All;cbn[length]in Length;try discriminate;constructor.
 - eapply All with(index:=0%nat);reflexivity.
 - apply IH;[injection Length;auto|intros index a b A B;eapply All with(index:=S index);assumption].
Qed.
Theorem fused_pool_rebase_and_advance:forall pending remaining source candidate index old next,
 fused_launch_pool pending source candidate->nth_error candidate index=Some old->
 NoDup(map participant_owner candidate)->
 (forall original,nth_error source index=Some original->fused_launch_participant remaining original next)->
 (forall other,other<>participant_owner old->pending_owner_queue other remaining=pending_owner_queue other pending)->
 fused_launch_pool remaining source(replace_collective index next candidate).
Proof.
 intros pending remaining source candidate index old next Pool Selected Distinct Changed Other.
 apply fused_pool_nth_construct.
 - assert(Size:forall threads index next,length(replace_collective index next threads)=length threads).
   { intros threads;induction threads;intros[|offset]replacement;cbn;auto. }
   rewrite Size;apply Forall2_length in Pool;exact Pool.
 - intros position first second First Second.
   destruct(nth_error_replace_cases _ _ _ _ _ Second)as[[Position Equal]|[Position Previous]].
   + subst position second;apply Changed;exact First.
   + destruct(fused_pool_lookup _ _ _ _ _ Pool Previous)as[original[Original Pair]].
     assert(first=original)by congruence;subst first.
     eapply fused_participant_rebase_queue;[exact Pair|apply Other].
     intro Equal;apply Position.
     eapply nodup_nth_error_unique with(values:=map participant_owner candidate)(value:=participant_owner old)(first:=position)(second:=index);
     [exact Distinct|rewrite nth_error_map,Previous;cbn;rewrite Equal;reflexivity|rewrite nth_error_map,Selected;reflexivity].
Qed.
Theorem fused_pool_replace_both:forall pending source candidate index first second next,
 fused_launch_pool pending source candidate->nth_error source index=Some first->nth_error candidate index=Some second->
 fused_launch_participant pending next next->
 fused_launch_pool pending(replace_collective index next source)(replace_collective index next candidate).
Proof.
 intros pending source candidate index first second next Pool;revert index first second;
 induction Pool;intros[|index]first second First Second Next;cbn in First,Second;try discriminate;cbn[replace_collective];constructor.
 - exact Next.
 - exact Pool.
 - exact H.
 - eapply IHPool;[exact First|exact Second|exact Next].
Qed.
Theorem fused_pool_ready_advance:forall capabilities pending source candidate current ahead index thread next ahead_after observation,
 fused_launch_pool pending source candidate->nth_error source index=Some thread->nth_error candidate index=Some thread->
 pending_owner_queue(participant_owner thread)pending=[]->pending_write_frame iw cfg pending current ahead->
 step_collective_thread settings capabilities thread ahead=Returned(next,ahead_after)->
 collective_access settings thread ahead=Returned observation->
 (forall earlier event,In earlier pending->observation=Some event->~byte_conflict earlier event)->
 exists after,step_collective_thread settings capabilities thread current=Returned(next,after)/\
 collective_access settings thread current=Returned observation/\pending_write_frame iw cfg pending after ahead_after/\
 fused_launch_pool pending(replace_collective index next source)(replace_collective index next candidate).
Proof.
 intros capabilities pending source candidate current ahead index thread next ahead_after observation
 Pool First Second Queue Frame Step Access Independent.
 destruct(pending_write_frame_collective_replay settings capabilities pending current ahead thread next ahead_after observation Frame Step Access Independent)
 as[after[Actual[Recorded Pending]]].
 exists after;split;[exact Actual|];split;[exact Recorded|];split;[exact Pending|].
 eapply fused_pool_replace_both;[exact Pool|exact First|exact Second|].
 constructor;unfold participant_owner in *;rewrite(step_collective_context _ _ _ _ _ _ Step);exact Queue.
Qed.
Theorem fused_pool_uniform:forall pending source candidate,
 fused_launch_pool pending(collective_threads source)(collective_threads candidate)->
 collective_uniform source->collective_uniform candidate.
Proof.
 intros pending source candidate Pool Uniform thread wait Member Waiting peer Peer.
 apply In_nth_error in Member as[index Selected].
 destruct(fused_pool_lookup _ _ _ _ _ Pool Selected)as[original[Original Pair]].
 pose proof(fused_participant_pending_pair _ _ _ Pair)as Pending.
 assert(Same:original=thread)by(eapply pending_thread_pair_waiting;[exact Pending|exact Waiting]);subst original.
 apply filter_In in Peer as[Peer Block].
 apply In_nth_error in Peer as[peer_index PeerSelected].
 destruct(fused_pool_lookup _ _ _ _ _ Pool PeerSelected)as[old_peer[OldPeer PeerPair]].
 pose proof(fused_participant_pending_pair _ _ _ PeerPair)as PeerPending.
 assert(OldMember:In old_peer(block_participants(block_of_thread thread)(collective_threads source))).
 { apply filter_In;split;[eapply nth_error_In;exact OldPeer|].
   rewrite(pending_thread_pair_block _ _ PeerPending);exact Block. }
 destruct(Uniform thread wait(nth_error_In _ _ Original)Waiting old_peer OldMember)as[Match|[NotWaiting Live]].
 - destruct(waiting_matches_sound _ _ Match)as[old_wait[OldWait Rest]].
   destruct PeerPending as[Context[Equal|[SourceWait CandidateWait]]];[subst old_peer;left;exact Match|congruence].
 - right;split.
   + destruct PeerPending as[Context[Equal|[SourceWait CandidateWait]]];[subst old_peer;exact NotWaiting|exact CandidateWait].
   + intro Finished;apply Live;apply(proj2(fused_participant_finished _ _ _ PeerPair));exact Finished.
Qed.
Theorem fused_participant_release:forall pending source candidate block,
 fused_launch_participant pending source candidate->
 fused_launch_participant pending(release_thread block source)(release_thread block candidate).
Proof.
 intros pending source candidate block Pair;destruct Pair.
 - constructor;unfold participant_owner;rewrite release_thread_context;exact H.
 - assert(Source:release_thread block(nonwaiting_thread context generation(fragment_control frame terminal))=nonwaiting_thread context generation(fragment_control frame terminal)).
   { unfold release_thread;cbn[nonwaiting_thread collective_wait];destruct(N.eqb _ _);reflexivity. }
   assert(Candidate:release_thread block(nonwaiting_thread context generation(fragment_control frame control))=nonwaiting_thread context generation(fragment_control frame control)).
   { unfold release_thread;cbn[nonwaiting_thread collective_wait];destruct(N.eqb _ _);reflexivity. }
   rewrite Source,Candidate;econstructor;eassumption.
Qed.
Theorem fused_pool_release:forall pending source candidate block,
 fused_launch_pool pending source candidate->
 fused_launch_pool pending(map(release_thread block)source)(map(release_thread block)candidate).
Proof.
 intros pending source candidate block Pool;induction Pool;cbn[map];constructor;[eapply fused_participant_release;exact H|exact IHPool].
Qed.
Theorem fused_pool_actual_release:forall pending source candidate index next events,
 collective_settings source=collective_settings candidate->collective_capabilities source=collective_capabilities candidate->
 fused_launch_pool pending(collective_threads source)(collective_threads candidate)->
 traced_action(ReleaseBlock index)candidate=Returned(next,events)->
 exists after,traced_action(ReleaseBlock index)source=Returned(after,events)/\
 fused_launch_pool pending(collective_threads after)(collective_threads next)/\
 collective_memory after=collective_memory source/\collective_memory next=collective_memory candidate.
Proof.
 intros pending source candidate index next events Settings Capabilities Pool Release.
 destruct(pending_pool_actual_release _ _ _ _ _ Settings Capabilities(fused_pool_pending_pairs _ _ _ Pool)Release)
  as[after[Actual[Pairs[SourceMemory[CandidateMemory Publications]]]]].
 exists after;split;[exact Actual|];split;[|split;assumption].
 destruct(traced_release_origin _ _ _ _ Release)as[thread[wait[At[Waiting[Guards[Ready[Next Events]]]]]]].
 destruct(traced_release_origin _ _ _ _ Actual)as[original[token[Original[OriginalWaiting[OriginalGuards[OriginalReady[After OriginalEvents]]]]]]].
 rewrite Next,After;cbn[released_state with_collective collective_threads].
 destruct(pending_release_pool_lookup _ _ _ _ (fused_pool_pending_pairs _ _ _ Pool)At)as[matched[Match Pair]].
 assert(matched=thread)by(eapply pending_thread_pair_waiting;[exact Pair|exact Waiting]).
 assert(original=thread)by congruence;subst original;apply fused_pool_release;exact Pool.
Qed.

Theorem fused_pool_finished_pending_empty:forall pending source candidate,
 fused_launch_pool pending source candidate->Forall(fun event=>In(event_owner event)(collective_owners candidate))pending->
 Forall(fun thread=>thread_state(collective_thread thread)=ThreadFinished)candidate->pending=[].
Proof.
 intros pending source candidate Pool Owners Finished.
 assert(Queues:Forall(fun thread=>thread_state(collective_thread thread)=ThreadFinished->pending_owner_queue(participant_owner thread)pending=[])candidate).
 { clear Owners Finished;induction Pool;constructor;[|exact IHPool].
   intro Done;destruct H;[exact H|].
   cbn[nonwaiting_thread collective_thread thread_state]in Done;apply fragment_control_finished_iff in Done.
   exfalso;eapply inferred_trail_to_live_boundary_is_live;[exact H0|exact H|exact Done]. }
 assert(Empty:forall thread,In thread candidate->pending_owner_queue(participant_owner thread)pending=[]).
 { intros thread Member;apply(proj1(Forall_forall _ _)Queues thread Member);apply(proj1(Forall_forall _ _)Finished thread Member). }
 destruct pending as[|event rest];[reflexivity|].
 inversion Owners as[|first tail Owner Other];subst.
 unfold collective_owners,pool_owners in Owner;apply in_map_iff in Owner as[physical[Own Member]].
 apply in_map_iff in Member as[thread[Equal Member]];subst physical.
 pose proof(Empty thread Member)as Queue.
 assert(Present:In event(pending_owner_queue(participant_owner thread)(event::rest))).
 { apply pending_owner_queue_member;split;[left;reflexivity|symmetry;exact Own]. }
 rewrite Queue in Present;contradiction.
Qed.
Theorem fused_pool_finished_memory:forall pending source candidate current ahead,
 fused_launch_pool pending source candidate->Forall(fun event=>In(event_owner event)(collective_owners candidate))pending->
 Forall(fun thread=>thread_state(collective_thread thread)=ThreadFinished)candidate->
 pending_write_frame iw cfg pending current ahead->byte_memory_equiv current ahead.
Proof.
 intros pending source candidate current ahead Pool Owners Finished Frame.
 rewrite(fused_pool_finished_pending_empty _ _ _ Pool Owners Finished)in Frame;eapply pending_write_frame_empty;exact Frame.
Qed.
Theorem fused_pool_finished_exact_threads:forall pending source candidate,
 fused_launch_pool pending source candidate->
 Forall(fun thread=>thread_state(collective_thread thread)=ThreadFinished)candidate->source=candidate.
Proof.
 intros pending source candidate Pool;induction Pool;intro Finished;[reflexivity|].
 inversion Finished as[|thread rest Done Tail];subst thread rest.
 assert(Same:x=y).
 { destruct H;[reflexivity|].
   cbn[nonwaiting_thread collective_thread thread_state]in Done;apply fragment_control_finished_iff in Done.
   exfalso;eapply inferred_trail_to_live_boundary_is_live;[exact H0|exact H|exact Done]. }
 rewrite Same,(IHPool Tail);reflexivity.
Qed.
Theorem fused_finished_launch_equivalence:forall pending source candidate,
 fused_launch_pool pending(collective_threads source)(collective_threads candidate)->
 Forall(fun event=>In(event_owner event)(collective_owners(collective_threads candidate)))pending->
 collective_finished candidate->collective_settings source=collective_settings candidate->
 collective_capabilities source=collective_capabilities candidate->collective_publications source=collective_publications candidate->
 pending_write_frame iw cfg pending(collective_memory candidate)(collective_memory source)->
 collective_finished source/\block_state_equiv source candidate.
Proof.
 intros pending source candidate Pool Owners Finished Settings Capabilities Publications Frame.
 assert(Controls:Forall(fun thread=>thread_state(collective_thread thread)=ThreadFinished)(collective_threads candidate)).
 { eapply Forall_impl;[|exact Finished];intros thread[Done Wait];exact Done. }
 pose proof(fused_pool_finished_exact_threads _ _ _ Pool Controls)as Threads.
 pose proof(fused_pool_finished_memory _ _ _ _ _ Pool Owners Controls Frame)as Memory.
 split;[unfold collective_finished;rewrite Threads;exact Finished|].
 split;[exact Settings|];split;[exact Capabilities|];split;[exact Threads|];split.
 - apply byte_memory_equiv_sym;exact Memory.
 - intro block;rewrite Publications;reflexivity.
Qed.
Theorem fused_finished_launch_refinement:forall source_initial(certificate:operational_source_certificate source_initial)pending source candidate other,
 reachable_collective source_initial source->reachable_collective source_initial other->collective_finished other->
 fused_launch_pool pending(collective_threads source)(collective_threads candidate)->
 Forall(fun event=>In(event_owner event)(collective_owners(collective_threads candidate)))pending->
 collective_finished candidate->collective_settings source=collective_settings candidate->
 collective_capabilities source=collective_capabilities candidate->collective_publications source=collective_publications candidate->
 pending_write_frame iw cfg pending(collective_memory candidate)(collective_memory source)->block_state_equiv candidate other.
Proof.
 intros source_initial certificate pending source candidate other Reach OtherReach OtherFinished Pool Owners Finished Settings Capabilities Publications Frame.
 destruct(fused_finished_launch_equivalence _ _ _ Pool Owners Finished Settings Capabilities Publications Frame)as[SourceFinished Same].
 eapply block_state_equiv_trans;[apply block_state_equiv_sym;exact Same|].
 eapply admitted_finished_prefixes_equivalent;[exact certificate|exact Reach|exact SourceFinished|exact OtherReach|exact OtherFinished].
Qed.
End Participants.
