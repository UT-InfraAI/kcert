(** Reserved-root provenance holds through actual thread steps and barrier releases. *)
From Stdlib Require Import Lists.List NArith.NArith Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace Progress FixedViews Invocation OperationalCommutation BlockCommutation.
From Kcert.Analyses Require Import collective.SingleBarrierCollective.
From Kcert.Analyses Require Import memory.RootViewProvenance.
Import ListNotations.
Section Roots.
Variable roots:list nat.
Variable P:Memref.memref_descriptor->Prop.
Definition root_barrier_thread_views thread:=
 root_control_views roots P(thread_state(collective_thread thread)) /\
 forall wait,collective_wait thread=Some wait->root_control_views roots P(wait_resume wait).
Definition root_collective_views state:=Forall root_barrier_thread_views(collective_threads state).
Theorem root_collective_thread_step:forall settings capabilities thread memory next final,
 root_barrier_thread_views thread->step_collective_thread settings capabilities thread memory=Returned(next,final)->
 root_barrier_thread_views next.
Proof.
 intros settings capabilities[[context control]generation wait]memory next final[Views Waiting]Step.
 cbn[collective_thread thread_state]in Views.
 unfold step_collective_thread in Step;cbn[collective_thread thread_context collective_wait thread_state]in Step.
 destruct(check_bound_launch_context _ _ _)as[[]|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate.
 destruct wait;[discriminate|].
 destruct control as[expected types region env rest|].
 - destruct region as[kind ids|instruction region].
   + destruct(step_thread _ _ _ _ _)as[[active written]|reason| |reason|reason]eqn:Actual;cbn[bind_execution]in Step;try discriminate.
     inversion Step;subst next final;split;[eapply root_step_thread_views;eassumption|intros;discriminate].
   + destruct instruction.
     all:try(solve[destruct(step_thread _ _ _ _ _)as[[active written]|reason| |reason|reason]eqn:Actual;
     cbn[bind_execution]in Step;try discriminate;inversion Step;subst next final;split;
     [eapply root_step_thread_views;eassumption|intros;discriminate]]).
     destruct(_&&_);[|discriminate];destruct operands;[|discriminate].
     inversion Step;subst next final;split;[exact Views|].
     intros actual Same;inversion Same;subst actual;cbn[wait_resume root_control_views].
     destruct Views as[Region[Environment Continuation]];cbn[root_fixed_views_region root_fixed_views_instruction]in Region.
     split;[exact Region|];auto.
 - destruct(step_thread _ _ _ _ _)as[[active written]|reason| |reason|reason]eqn:Actual;cbn[bind_execution]in Step;try discriminate.
   inversion Step;subst next final;split;[eapply root_step_thread_views;eassumption|intros;discriminate].
Qed.
Theorem root_release_thread_views:forall block thread,
 root_barrier_thread_views thread->root_barrier_thread_views(release_thread block thread).
Proof.
 intros block thread[Views Waiting];unfold release_thread.
 destruct(N.eqb(block_of_thread thread)block);[|split;assumption].
 destruct(collective_wait thread)as[wait|]eqn:Wait.
 - split;[apply(Waiting wait);reflexivity|intros;discriminate].
 - split;[exact Views|intros actual Known;rewrite Wait in Known;discriminate].
Qed.
Theorem root_collective_action_views:forall state action next events,
 root_collective_views state->traced_action action state=Returned(next,events)->root_collective_views next.
Proof.
 intros state[index|index]next events Views Step.
 - destruct(traced_advance_origin _ _ _ _ Step)as[thread[after[memory[observation[At[Local[Access[Next Events]]]]]]]].
   assert(One:root_barrier_thread_views thread).
   { apply(proj1(Forall_forall _ _)Views);eapply nth_error_In;exact At. }
   subst next;cbn[root_collective_views released_state with_collective collective_threads].
   apply single_barrier_replace_Forall;[exact Views|eapply root_collective_thread_step;eassumption].
 - destruct(traced_release_origin _ _ _ _ Step)as[thread[wait[At[Wait[Guards[Ready[Next Events]]]]]]].
   subst next;unfold root_collective_views,released_state,with_collective;cbn[collective_threads];rewrite Forall_map.
   unfold root_collective_views in Views;rewrite Forall_forall in Views|-*;intros member Present;apply root_release_thread_views,Views,Present.
Qed.
Theorem root_collective_reachable_views:forall initial state,
 root_collective_views initial->reachable_collective initial state->root_collective_views state.
Proof.
 intros initial state Views Reachable;induction Reachable;[exact Views|eapply root_collective_action_views;eassumption].
Qed.
End Roots.
Theorem root_initialized_waits_absent:forall settings capabilities body participants memory initial,
 initialize_barriers settings capabilities body participants memory=Returned initial->
 forall thread,In thread(collective_threads initial)->collective_wait thread=None.
Proof.
 intros settings capabilities body participants memory initial Initialized thread Member.
 rewrite(Invocation.initialize_barriers_pool _ _ _ _ _ _ Initialized)in Member.
 apply in_map_iff in Member as[participant[<- Member]];reflexivity.
Qed.
