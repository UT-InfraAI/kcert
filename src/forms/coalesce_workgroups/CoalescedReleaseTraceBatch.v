(** Actual independent releases retain their occurrence and participant lists. *)
From Stdlib Require Import Lists.List NArith.NArith Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory Interleaving Barrier Trace BlockCommutation.
From Kcert.Analyses Require Import coalesce.CoalescedBarrierBatch.
Import ListNotations.
Definition coalesced_block_publication token threads block:=
 {|publication_block:=block;publication_occurrence:=token;
   publication_participants:=collective_owners(block_participants block threads)|}.
Definition coalesced_token_ready state token request:=
 coalesced_release_ready state(fst request)(snd request) /\
 forallb(waiting_matches token)(block_participants(snd request)(collective_threads state))=true.
Lemma coalesced_token_release:forall state token index block,
 coalesced_token_ready state token(index,block)->
 traced_action(ReleaseBlock index)state=Returned
 (released_state state block(coalesced_block_publication token(collective_threads state)block),
 [PublicationEvent(coalesced_block_publication token(collective_threads state)block)]).
Proof.
 intros state token index block[[thread[wait[Thread[Block[Wait[Guards Ready]]]]]]Token];cbn[fst snd]in *.
 assert(Member:In thread(block_participants block(collective_threads state))).
 { unfold block_participants;apply filter_In;split;[eapply nth_error_In;exact Thread|apply N.eqb_eq;exact Block]. }
 apply forallb_forall with(x:=thread)in Token;[|exact Member].
 destruct(waiting_matches_sound _ _ Token)as[actual[Actual[Occurrence Generation]]].
 rewrite Wait in Actual;inversion Actual;subst actual.
 apply traced_release_construct;unfold release_block;rewrite Thread,Wait,Block,Guards.
 rewrite Ready;rewrite Occurrence;reflexivity.
Qed.
Lemma coalesced_token_ready_survives:forall state next token request index block,
 coalesced_token_ready state token request->coalesced_release_ready state index block->
 snd request<>block->release_block index state=Returned next->coalesced_token_ready next token request.
Proof.
 intros state next token request index block[Ready Token]Other Different Release;split.
 - eapply coalesced_release_ready_survives_other;eassumption.
 - destruct(release_block_origin _ _ _ Release)as[thread[wait[Thread[Wait[Guards[Uniform Next]]]]]].
   destruct Other as[known[known_wait[Known[Block Rest]]]];rewrite Known in Thread;inversion Thread;subst thread.
   subst next;cbn[released_state with_collective collective_threads].
   rewrite block_participants_release_other;[exact Token|congruence].
Qed.
Theorem coalesced_token_release_batch:forall requests state token,
 NoDup(map snd requests)->Forall(coalesced_token_ready state token)requests->
 exists next,run_trace(map(fun request=>ReleaseBlock(fst request))requests)state=Returned
 (next,map(fun request=>PublicationEvent(coalesced_block_publication token(collective_threads state)(snd request)))requests) /\
 collective_threads next=coalesced_release_pool(map snd requests)(collective_threads state) /\
 collective_memory next=collective_memory state /\
 collective_settings next=collective_settings state /\collective_capabilities next=collective_capabilities state.
Proof.
 induction requests as[|[index block]rest IH];intros state token Unique Ready.
 - exists state;repeat split;reflexivity.
 - inversion Unique as[|head tail Absent TailUnique];subst head tail;cbn[snd]in Absent.
   inversion Ready as[|request tail First Rest];subst request tail.
   pose proof(coalesced_token_release _ _ _ _ First)as Traced.
   set(middle:=released_state state block(coalesced_block_publication token(collective_threads state)block)).
   assert(Release:release_block index state=Returned middle).
   { pose proof(traced_action_erasure(ReleaseBlock index)state)as Erased;rewrite Traced in Erased;exact(eq_sym Erased). }
   assert(NextReady:Forall(coalesced_token_ready middle token)rest).
   { apply Forall_forall;intros request Member;apply Forall_forall with(x:=request)in Rest;[|exact Member].
     eapply coalesced_token_ready_survives;[exact Rest|exact(proj1 First)| |exact Release].
     intro Same;cbn[snd]in Same;apply Absent;rewrite <-Same;apply in_map;exact Member. }
   destruct(IH middle token TailUnique NextReady)as[next[Run[Threads[Memory[Settings Capabilities]]]]].
   assert(Publications:map(fun request=>PublicationEvent(coalesced_block_publication token(collective_threads middle)(snd request)))rest=
    map(fun request=>PublicationEvent(coalesced_block_publication token(collective_threads state)(snd request)))rest).
   { apply map_ext_in;intros request Member;unfold coalesced_block_publication;subst middle;cbn[released_state with_collective collective_threads].
     rewrite block_participants_release_other;[reflexivity|].
     intro Same;cbn[snd]in Same;apply Absent;rewrite <-Same;apply in_map;exact Member. }
   exists next;split.
   + change(bind_execution(traced_action(ReleaseBlock index)state)(fun '(after,events)=>
       bind_execution(run_trace(map(fun request=>ReleaseBlock(fst request))rest)after)(fun '(final,later)=>
       Returned(final,events++later)))=Returned(next,PublicationEvent(coalesced_block_publication token(collective_threads state)block)::map(fun request=>PublicationEvent(coalesced_block_publication token(collective_threads state)(snd request)))rest)).
     rewrite Traced;cbn[bind_execution];fold middle.
     rewrite Run;cbn[bind_execution];rewrite Publications;reflexivity.
   + subst middle;cbn[released_state with_collective collective_threads collective_memory collective_settings collective_capabilities]in *.
     cbn[map snd coalesced_release_pool];auto.
Qed.
