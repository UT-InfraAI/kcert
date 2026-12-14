(** Source membership and environment frames survive arrival and release. *)
From Stdlib Require Import Lists.List Bool.Bool NArith.NArith.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace Progress
 OperationalCommutation BlockCommutation.
From Kcert.Analyses Require Import execution.StructuredControlFrame admission.MappedCollectiveAdmission base.LaunchInitialization.
Import ListNotations.
Definition structured_barrier_thread_frame root P thread:=
 structured_control_frame root P(thread_state(collective_thread thread))/\
 match collective_wait thread with None=>True|Some wait=>structured_control_frame root P(wait_resume wait)end.
Definition collective_structured_frame root P state:=Forall(structured_barrier_thread_frame root P)(collective_threads state).

Theorem step_collective_thread_structured_frame:forall root P settings capabilities thread memory next final,
 environment_frame_property P->structured_barrier_thread_frame root P thread->
 step_collective_thread settings capabilities thread memory=Returned(next,final)->structured_barrier_thread_frame root P next.
Proof.
 intros root P settings capabilities[[context control]generation wait]memory next final Stable[Control Resume]Step.
 unfold step_collective_thread in Step;cbn[collective_thread thread_context collective_wait thread_state]in Step.
 destruct(check_bound_launch_context _ _ _)as[[]|reason| |reason|reason]eqn:Context;cbn[bind_execution]in Step;try discriminate.
 destruct wait as[wait|];[discriminate|].
 destruct control as[expected types region env continuation|].
 - destruct region as[kind ids|instruction following].
   + destruct(step_thread _ _ _ _ _)as[[active written]|reason| |reason|reason]eqn:Run;cbn[bind_execution]in Step;try discriminate.
     inversion Step;subst;split;[eapply structured_control_step_frame;[exact Stable|eapply bound_context_execution;exact Context|exact Control|exact Run]|exact I].
   + destruct instruction.
     all:try(destruct(step_thread _ _ _ _ _)as[[active written]|reason| |reason|reason]eqn:Run;cbn[bind_execution]in Step;try discriminate;
       inversion Step;subst;split;[eapply structured_control_step_frame;[exact Stable|eapply bound_context_execution;exact Context|exact Control|exact Run]|exact I]).
     destruct(_&&_);[|discriminate];destruct operands;[|discriminate];inversion Step;subst.
     split;[exact Control|];destruct Control as[Part[Env Rest]];split;[eapply structured_region_part_next;exact Part|split;assumption].
 - destruct(step_thread _ _ _ _ _)as[[active written]|reason| |reason|reason]eqn:Run;cbn[bind_execution]in Step;try discriminate.
   inversion Step;subst;split;[eapply structured_control_step_frame;[exact Stable|eapply bound_context_execution;exact Context|exact Control|exact Run]|exact I].
Qed.
Theorem release_thread_structured_frame:forall root P block thread,
 structured_barrier_thread_frame root P thread->structured_barrier_thread_frame root P(release_thread block thread).
Proof.
 intros root P block thread[Control Resume];unfold release_thread.
 destruct(N.eqb _ _);[|split;assumption];destruct(collective_wait thread)as[wait|]eqn:Wait.
 - cbn[structured_barrier_thread_frame collective_thread thread_state collective_wait];split;[exact Resume|exact I].
 - split;[exact Control|rewrite Wait;exact I].
Qed.
Theorem collective_structured_frame_step:forall root P state action next events,
 environment_frame_property P->collective_structured_frame root P state->
 traced_action action state=Returned(next,events)->collective_structured_frame root P next.
Proof.
 intros root P state[index|index]next events Stable All Step.
 - destruct(traced_advance_origin _ _ _ _ Step)as[thread[after[memory[observation[At[Local[Access[Next Events]]]]]]]].
   assert(One:structured_barrier_thread_frame root P thread)by(apply(proj1(Forall_forall _ _)All);eapply nth_error_In;exact At).
   subst next;cbn[collective_structured_frame with_collective collective_threads].
   apply replace_collective_Forall;[exact All|eapply step_collective_thread_structured_frame;eassumption].
 - destruct(traced_release_origin _ _ _ _ Step)as[thread[wait[At[Wait[Guards[AllWait[Next Events]]]]]]].
   subst next;cbn[collective_structured_frame released_state with_collective collective_threads].
   apply Forall_map;apply Forall_forall;intros peer Member.
   apply release_thread_structured_frame;apply(proj1(Forall_forall _ _)All);exact Member.
Qed.
Theorem collective_structured_frame_reachable:forall root P initial state,
 environment_frame_property P->collective_structured_frame root P initial->reachable_collective initial state->
 collective_structured_frame root P state.
Proof.
 intros root P initial state Stable Initial Reach;induction Reach;[exact Initial|].
 eapply collective_structured_frame_step;eassumption.
Qed.
Theorem collective_structured_frame_initial:forall root P settings capabilities contexts environment memory,
 P environment->collective_structured_frame root P(initial_launch_state settings capabilities contexts root environment memory).
Proof.
 intros;unfold collective_structured_frame;cbn[initial_launch_state collective_threads];unfold initial_launch_threads.
 apply Forall_forall;intros thread Member;apply in_map_iff in Member as[context[<- Member]].
 split;[|exact I];cbn[structured_control_frame initial_thread_control];split;[constructor|split;[exact H|exact I]].
Qed.
