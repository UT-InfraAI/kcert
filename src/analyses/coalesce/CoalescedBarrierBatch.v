(** Independent logical workgroups can release in one finite batch. *)
From Stdlib Require Import Lists.List NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.target Require Import Barrier.
From Kcert.Spec.machine Require Import ByteMemory Interleaving Barrier BlockCommutation.
Import ListNotations.
Definition coalesced_release_ready state index block:=exists thread wait,
 nth_error(collective_threads state)index=Some thread /\block_of_thread thread=block /\
 collective_wait thread=Some wait /\
 (barrier_capabilities_check(collective_capabilities state)&&
 block_completeb(settings_shape(collective_settings state))block(collective_owners(collective_threads state)))=true /\
 forallb(waiting_matches(wait_occurrence wait))(block_participants block(collective_threads state))=true.
Theorem coalesced_release_ready_completes:forall state index block,
 coalesced_release_ready state index block->exists next,release_block index state=Returned next.
Proof.
 intros state index block[thread[wait[Thread[Block[Wait[Guards Ready]]]]]].
 unfold release_block;rewrite Thread,Wait,Block,Guards,Ready;eexists;reflexivity.
Qed.
Theorem coalesced_release_ready_survives_other:forall state next index block other_index other_block,
 coalesced_release_ready state index block->coalesced_release_ready state other_index other_block->
 block<>other_block->release_block other_index state=Returned next->coalesced_release_ready next index block.
Proof.
 intros state next index block other_index other_block
 [thread[wait[Thread[Block[Wait[Guards Ready]]]]]]
 [other[other_wait[Other[OtherBlock[OtherWait[OtherGuards OtherReady]]]]]]Different Release.
 destruct(release_block_origin _ _ _ Release)as[actual[actual_wait[Actual[ActualWait[ActualGuard[ActualReady Next]]]]]].
 rewrite Other in Actual;inversion Actual;subst actual.
 rewrite OtherWait in ActualWait;inversion ActualWait;subst actual_wait.
 subst next;unfold released_state,coalesced_release_ready;cbn[with_collective collective_threads collective_settings collective_capabilities].
 exists thread,wait;split.
 - eapply release_pool_nth_other;[exact Thread|congruence].
 - split;[exact Block|];split;[exact Wait|];split.
   + rewrite release_pool_owners;exact Guards.
   + rewrite block_participants_release_other;[exact Ready|congruence].
Qed.
Fixpoint coalesced_release_pool blocks threads:=match blocks with
 |[]=>threads|block::rest=>coalesced_release_pool rest(map(release_thread block)threads)end.
Theorem coalesced_release_batch:forall requests state,
 NoDup(map snd requests)->
 Forall(fun request=>coalesced_release_ready state(fst request)(snd request))requests->
 exists next,run_barrier_schedule(map(fun request=>ReleaseBlock(fst request))requests)state=Returned next /\
 collective_threads next=coalesced_release_pool(map snd requests)(collective_threads state) /\
 collective_memory next=collective_memory state /\
 collective_settings next=collective_settings state /\collective_capabilities next=collective_capabilities state.
Proof.
 induction requests as[|[index block]rest IH];intros state Unique Ready.
 - exists state;repeat split;reflexivity.
 - inversion Unique as[|head tail Absent TailUnique];subst head tail.
   inversion Ready as[|request tail First Rest];subst request tail;cbn[fst snd]in First.
   destruct(coalesced_release_ready_completes _ _ _ First)as[middle Release].
   assert(NextReady:Forall(fun request=>coalesced_release_ready middle(fst request)(snd request))rest).
   { rewrite Forall_forall in Rest|-*;intros request Member.
     eapply coalesced_release_ready_survives_other;[exact(Rest request Member)|exact First| |exact Release].
     intro Same;apply Absent;rewrite <-Same;apply in_map;exact Member. }
   destruct(IH middle TailUnique NextReady)as[next[Run[Threads[Memory[Settings Capabilities]]]]].
   destruct(release_block_origin _ _ _ Release)as[thread[wait[Thread[Wait[Guards[Uniform Middle]]]]]].
   destruct First as[known[known_wait[Known[Block RestFirst]]]].
   rewrite Known in Thread;inversion Thread;subst thread.
   exists next;split.
   + cbn[map fst run_barrier_schedule collective_action];rewrite Release;cbn[bind_execution];exact Run.
   + subst middle;cbn[released_state with_collective collective_threads collective_memory collective_settings collective_capabilities]in *.
     rewrite Block in Threads;split;[exact Threads|];auto.
Qed.
