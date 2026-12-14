(** A block release can pass unfinished prefixes in other blocks.
    Waiting participants have already reached their common continuation. *)
From Stdlib Require Import Lists.List Bool.Bool NArith.NArith.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace Ordering
 OperationalCommutation BlockCommutation BlockAdvance.
Import ListNotations.
Definition pending_thread_pair(source candidate:barrier_thread):Prop:=
 thread_context(collective_thread source)=thread_context(collective_thread candidate)/\
 (source=candidate\/(collective_wait source=None/\collective_wait candidate=None)).
Definition pending_release_pool source candidate:=Forall2 pending_thread_pair source candidate.
Lemma pending_thread_pair_block:forall source candidate,
 pending_thread_pair source candidate->block_of_thread source=block_of_thread candidate.
Proof. intros source candidate[Context Rest];unfold block_of_thread;rewrite Context;reflexivity. Qed.
Lemma pending_thread_pair_waiting:forall source candidate wait,
 pending_thread_pair source candidate->collective_wait candidate=Some wait->source=candidate.
Proof. intros source candidate wait[Context[Equal|[Source Candidate]]]Waiting;[exact Equal|congruence]. Qed.
Theorem pending_release_pool_owners:forall source candidate,
 pending_release_pool source candidate->collective_owners source=collective_owners candidate.
Proof.
 intros source candidate Pool;induction Pool;[reflexivity|].
 cbn[collective_owners pool_owners map];destruct H as[Context Rest];rewrite Context;f_equal;exact IHPool.
Qed.
Theorem pending_release_pool_lookup:forall source candidate index thread,
 pending_release_pool source candidate->nth_error candidate index=Some thread->exists original,
 nth_error source index=Some original/\pending_thread_pair original thread.
Proof.
 intros source candidate index thread Pool;revert index thread;induction Pool;intros[|index]thread Selected;cbn in Selected;try discriminate.
 - injection Selected as <-;exists x;auto.
 - apply IHPool;exact Selected.
Qed.
Theorem pending_release_pool_ready_block:forall source candidate block token,
 pending_release_pool source candidate->forallb(waiting_matches token)(block_participants block candidate)=true->
 block_participants block source=block_participants block candidate.
Proof.
 intros source candidate block token Pool;induction Pool;intros Ready;[reflexivity|].
 unfold block_participants in *;cbn[filter]in *.
 rewrite(pending_thread_pair_block _ _ H).
 destruct(N.eqb(block_of_thread y)block)eqn:Block.
 - cbn[forallb]in Ready;apply Bool.andb_true_iff in Ready as[Head Tail].
   destruct(waiting_matches_sound _ _ Head)as[wait[Waiting Rest]].
   pose proof(pending_thread_pair_waiting _ _ _ H Waiting)as Equal;subst x;f_equal;apply IHPool;exact Tail.
 - apply IHPool;exact Ready.
Qed.
Theorem pending_release_thread_pair:forall source candidate block,
 pending_thread_pair source candidate->pending_thread_pair(release_thread block source)(release_thread block candidate).
Proof.
 intros source candidate block Pair;destruct Pair as[Context[Equal|[Source Candidate]]].
 - subst source;split;[reflexivity|left;reflexivity].
 - assert(A:release_thread block source=source)by(unfold release_thread;rewrite Source;destruct(N.eqb _ _);reflexivity).
   assert(B:release_thread block candidate=candidate)by(unfold release_thread;rewrite Candidate;destruct(N.eqb _ _);reflexivity).
   rewrite A,B;split;[exact Context|right;auto].
Qed.
Theorem pending_release_pool_after_release:forall source candidate block,
 pending_release_pool source candidate->pending_release_pool(map(release_thread block)source)(map(release_thread block)candidate).
Proof.
 intros source candidate block Pool;induction Pool;cbn[map];constructor;[apply pending_release_thread_pair;exact H|exact IHPool].
Qed.

Theorem pending_pool_actual_release:forall source candidate index next events,
 collective_settings source=collective_settings candidate->collective_capabilities source=collective_capabilities candidate->
 pending_release_pool(collective_threads source)(collective_threads candidate)->
 traced_action(ReleaseBlock index)candidate=Returned(next,events)->
 exists after,traced_action(ReleaseBlock index)source=Returned(after,events)/\
 pending_release_pool(collective_threads after)(collective_threads next)/\
 collective_memory after=collective_memory source/\collective_memory next=collective_memory candidate/\
 (collective_publications source=collective_publications candidate->collective_publications after=collective_publications next).
Proof.
 intros source candidate index next events Settings Capabilities Pool Release.
 destruct(traced_release_origin _ _ _ _ Release)as[thread[wait[Selected[Waiting[Guards[Ready[Next Events]]]]]]].
 destruct(pending_release_pool_lookup _ _ _ _ Pool Selected)as[original[Original Pair]].
 pose proof(pending_thread_pair_waiting _ _ _ Pair Waiting)as Equal;subst original.
 pose proof(pending_release_pool_ready_block _ _ _ _ Pool Ready)as Participants.
 pose proof(pending_release_pool_owners _ _ Pool)as Owners.
 set(publication:=release_publication thread wait(collective_threads candidate)).
 set(after:=released_state source(block_of_thread thread)publication).
 assert(Execute:release_block index source=Returned after).
 { unfold release_block;rewrite Original,Waiting,Capabilities,Settings,Owners,Guards,Participants,Ready.
   unfold after,released_state,publication,release_publication;reflexivity. }
 exists after;split.
 - rewrite Events;apply traced_release_construct;exact Execute.
 - rewrite Next;split.
   + unfold after,released_state;cbn[with_collective collective_threads];apply pending_release_pool_after_release;exact Pool.
   + split;[reflexivity|];split;[reflexivity|].
     intro Publications;unfold after,released_state;cbn[with_collective collective_publications];rewrite Publications;reflexivity.
Qed.
