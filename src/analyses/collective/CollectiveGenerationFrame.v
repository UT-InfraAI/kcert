(** Actual block releases keep all participants in a block at one generation. *)
From Stdlib Require Import Lists.List Bool.Bool NArith.NArith.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace Progress OperationalCommutation BlockCommutation.
From Kcert.Analyses Require Import collective.CollectivePoolExecution.
Import ListNotations.
Definition block_generations_uniform threads:Prop:=forall first second,
 In first threads->In second threads->block_of_thread first=block_of_thread second->collective_generation first=collective_generation second.
Theorem collective_step_generation:forall settings capabilities thread memory next final,
 step_collective_thread settings capabilities thread memory=Returned(next,final)->collective_generation next=collective_generation thread.
Proof.
 intros settings capabilities thread memory next final Step;unfold step_collective_thread in Step.
 destruct(check_bound_launch_context _ _ _)as[[]|reason| |reason|reason];cbn in Step;try discriminate.
 destruct(collective_wait thread);[discriminate|].
 destruct(thread_state(collective_thread thread))as[expected types region env rest|];
 [destruct region as[kind ids|instruction following];[|destruct instruction]|];cbn -[step_thread]in Step.
 all:try(match type of Step with context[step_thread ?iw ?cfg ?ctx ?c ?m]=>
  destruct(step_thread iw cfg ctx c m)as[[control stored]|reason| |reason|reason];cbn in Step;try discriminate;inversion Step;reflexivity end).
 destruct(barrier_capabilities_check capabilities&&barrier_declaration_check operation);[|discriminate].
 destruct operands;[|discriminate];inversion Step;reflexivity.
Qed.
Lemma generation_frame_member:forall first second,
 Forall2(fun old next=>block_of_thread next=block_of_thread old/\collective_generation next=collective_generation old)first second->
 forall thread,In thread second->exists original,In original first/\block_of_thread thread=block_of_thread original/\
 collective_generation thread=collective_generation original.
Proof.
 intros first second Frame;induction Frame;intros thread Member;cbn in Member;[contradiction|].
 destruct Member as[<-|Member];[exists x;split;[left;reflexivity|exact H]|].
 destruct(IHFrame thread Member)as[original[Present Rest]];exists original;split;[right;exact Present|exact Rest].
Qed.
Theorem block_generation_frame_uniform:forall first second,
 Forall2(fun old next=>block_of_thread next=block_of_thread old/\collective_generation next=collective_generation old)first second->
 block_generations_uniform first->block_generations_uniform second.
Proof.
 intros first second Frame Uniform a b A B Same.
 destruct(generation_frame_member _ _ Frame a A)as[old_a[OldA[BlockA GenA]]].
 destruct(generation_frame_member _ _ Frame b B)as[old_b[OldB[BlockB GenB]]].
 rewrite GenA,GenB;apply Uniform;[exact OldA|exact OldB|congruence].
Qed.
Lemma generation_frame_identity:forall threads,
 Forall2(fun old current=>block_of_thread current=block_of_thread old/\collective_generation current=collective_generation old)threads threads.
Proof. induction threads;constructor;[split;reflexivity|exact IHthreads]. Qed.
Theorem replaced_generation_frame:forall threads index original next,
 nth_error threads index=Some original->block_of_thread next=block_of_thread original->
 collective_generation next=collective_generation original->
 Forall2(fun old current=>block_of_thread current=block_of_thread old/\collective_generation current=collective_generation old)
 threads(replace_collective index next threads).
Proof.
 induction threads as[|head threads IH];intros[|index]original next Selected Block Generation;cbn in Selected;try discriminate;cbn[replace_collective].
 - injection Selected as <-;constructor;[split;assumption|apply generation_frame_identity].
 - constructor;[split;reflexivity|eapply IH;eassumption].
Qed.
Theorem ready_release_generation:forall block token threads thread,
 forallb(waiting_matches token)(block_participants block threads)=true->In thread threads->
 collective_generation(release_thread block thread)=
 (if N.eqb(block_of_thread thread)block then N.succ(collective_generation thread)else collective_generation thread).
Proof.
 intros block token threads thread Ready Member;destruct(N.eqb(block_of_thread thread)block)eqn:Block.
 - assert(Selected:In thread(block_participants block threads))by(apply filter_In;split;assumption).
   apply forallb_forall with(x:=thread)in Ready;[|exact Selected].
   destruct(waiting_matches_sound _ _ Ready)as[wait[Waiting Rest]].
   unfold release_thread;rewrite Block,Waiting;reflexivity.
 - unfold release_thread;rewrite Block;reflexivity.
Qed.
Theorem block_generation_release_uniform:forall threads block token,
 block_generations_uniform threads->forallb(waiting_matches token)(block_participants block threads)=true->
 block_generations_uniform(map(release_thread block)threads).
Proof.
 intros threads block token Uniform Ready first second First Second Same.
 apply in_map_iff in First as[a[<- A]];apply in_map_iff in Second as[b[<- B]].
 rewrite !release_thread_block in Same.
 rewrite(ready_release_generation block token threads a Ready A),(ready_release_generation block token threads b Ready B),Same,
  (Uniform a b A B Same);reflexivity.
Qed.
Theorem collective_action_generation_uniform:forall state action next events,
 block_generations_uniform(collective_threads state)->traced_action action state=Returned(next,events)->
 block_generations_uniform(collective_threads next).
Proof.
 intros state[index|index]next events Uniform Action.
 - destruct(traced_advance_origin _ _ _ _ Action)as[thread[after[memory[observation[At[Step[Access[Next Events]]]]]]]].
   rewrite Next;cbn[with_collective collective_threads];eapply block_generation_frame_uniform;[|exact Uniform].
   eapply replaced_generation_frame;[exact At| |eapply collective_step_generation;exact Step].
   unfold block_of_thread;rewrite(step_collective_context _ _ _ _ _ _ Step);reflexivity.
 - destruct(traced_release_origin _ _ _ _ Action)as[thread[wait[At[Waiting[Guards[Ready[Next Events]]]]]]].
   rewrite Next;cbn[released_state with_collective collective_threads];eapply block_generation_release_uniform;[exact Uniform|exact Ready].
Qed.
Theorem reachable_generation_uniform:forall initial state,
 block_generations_uniform(collective_threads initial)->reachable_collective initial state->
 block_generations_uniform(collective_threads state).
Proof.
 intros initial state Uniform Reach;induction Reach;[exact Uniform|eapply collective_action_generation_uniform;eassumption].
Qed.
Theorem one_generation_pool_uniform:forall threads generation,
 Forall(fun thread=>collective_generation thread=generation)threads->block_generations_uniform threads.
Proof.
 intros threads generation All first second First Second Block.
 rewrite(proj1(Forall_forall _ _)All first First),(proj1(Forall_forall _ _)All second Second);reflexivity.
Qed.

Definition generation_barrier_headb control:=match control with
 |ThreadRunning _ _ (RegionDo(BarrierInstruction _ _)_)_ _=>true|_=>false end.
Definition zero_generation_barrier thread:=collective_generation thread=0%N->
 generation_barrier_headb(thread_state(collective_thread thread))=true.
Theorem collective_step_zero_generation_barrier:forall settings capabilities thread memory next final,
 zero_generation_barrier thread->step_collective_thread settings capabilities thread memory=Returned(next,final)->
 zero_generation_barrier next.
Proof.
 intros settings capabilities thread memory next final Before Step Zero.
 pose proof(collective_step_generation _ _ _ _ _ _ Step)as Generation.
 assert(Head:generation_barrier_headb(thread_state(collective_thread thread))=true)by(apply Before;congruence).
 destruct(thread_state(collective_thread thread))as[expected types body env rest|]eqn:Control;[|discriminate].
 destruct body as[kind ids|instruction following];[discriminate|];destruct instruction;try discriminate.
 unfold step_collective_thread in Step.
 destruct(check_bound_launch_context _ _ _)as[[]|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate.
 destruct(collective_wait thread);[discriminate|];rewrite Control in Step.
 destruct(barrier_capabilities_check capabilities&&barrier_declaration_check operation);[|discriminate].
 destruct operands;[|discriminate];injection Step as <- <-;cbn[collective_thread];rewrite Control;reflexivity.
Qed.
Theorem release_zero_generation_barrier:forall block thread,
 zero_generation_barrier thread->zero_generation_barrier(release_thread block thread).
Proof.
 intros block thread Before;unfold zero_generation_barrier;intro Zero.
 unfold release_thread in Zero|-*;destruct(N.eqb(block_of_thread thread)block);[|apply Before;exact Zero].
 destruct(collective_wait thread);[cbn[collective_generation]in Zero;destruct(collective_generation thread);discriminate|apply Before;exact Zero].
Qed.
Theorem collective_action_zero_generation_barrier:forall state action next events,
 Forall zero_generation_barrier(collective_threads state)->traced_action action state=Returned(next,events)->
 Forall zero_generation_barrier(collective_threads next).
Proof.
 intros state[index|index]next events Before Action.
 - destruct(traced_advance_origin _ _ _ _ Action)as[thread[after[memory[observation[At[Step[Access[Next Events]]]]]]]].
   rewrite Next;cbn[with_collective collective_threads];apply replace_collective_Forall_except.
   + eapply collective_step_zero_generation_barrier;[|exact Step].
     apply(proj1(Forall_forall _ _)Before);eapply nth_error_In;exact At.
   + intros position current Other Selected;apply(proj1(Forall_forall _ _)Before);eapply nth_error_In;exact Selected.
 - destruct(traced_release_origin _ _ _ _ Action)as[thread[wait[At[Waiting[Guards[Ready[Next Events]]]]]]].
   rewrite Next;cbn[released_state with_collective collective_threads];apply Forall_forall.
   intros current Member;apply in_map_iff in Member as[old[<- Member]].
   apply release_zero_generation_barrier;apply(proj1(Forall_forall _ _)Before old Member).
Qed.
Theorem reachable_zero_generation_barrier:forall initial state,
 Forall zero_generation_barrier(collective_threads initial)->reachable_collective initial state->
 Forall zero_generation_barrier(collective_threads state).
Proof.
 intros initial state Before Reach;induction Reach;[exact Before|eapply collective_action_zero_generation_barrier;eassumption].
Qed.
Theorem zero_generation_access_is_silent:forall settings thread memory event,
 zero_generation_barrier thread->collective_generation thread=0%N->collective_access settings thread memory=Returned(Some event)->False.
Proof.
 intros settings thread memory event Before Zero Access;pose proof(Before Zero)as Head.
 destruct(thread_state(collective_thread thread))as[expected types body env rest|]eqn:Control;[|discriminate].
 destruct body as[kind ids|instruction following];[discriminate|];destruct instruction;try discriminate.
 unfold collective_access in Access;rewrite Control in Access;discriminate.
Qed.
Theorem later_access_differs_from_initial_generation:forall settings threads thread earlier memory event,
 block_generations_uniform threads->Forall zero_generation_barrier threads->In thread threads->In earlier threads->
 collective_generation earlier=0%N->collective_access settings thread memory=Returned(Some event)->
 block_of_thread earlier<>block_of_thread thread.
Proof.
 intros settings threads thread earlier memory event Uniform Heads Thread Earlier Zero Access Same.
 eapply zero_generation_access_is_silent;
 [apply(proj1(Forall_forall _ _)Heads thread Thread)| |exact Access].
 rewrite<-(Uniform earlier thread Earlier Thread Same);exact Zero.
Qed.
