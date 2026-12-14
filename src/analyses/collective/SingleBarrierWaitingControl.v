(** * Actual waiting states retain their exact barrier control and environment.
    Publication capabilities can therefore be recovered from every real waiter. *)
From Stdlib Require Import Lists.List Bool.Bool NArith.NArith.
From Kcert.Spec.ir Require Import RuntimeBinding StructuredIR ExecutionOutcome.
From Kcert.Spec.target Require Import Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier FixedViews Invocation Trace Progress OperationalCommutation BlockCommutation.
From Kcert.Analyses Require Import collective.SingleBarrierControl collective.SingleBarrierCollective.
Import ListNotations.
Definition single_barrier_exact_wait operation following thread :=forall wait,
 collective_wait thread=Some wait ->exists env,
 thread_state(collective_thread thread)=ThreadRunning ReturnExit[](RegionDo(BarrierInstruction operation[])following)env FinishThread /\
 wait_resume wait=ThreadRunning ReturnExit[]following env FinishThread.
Definition single_barrier_wait_pool operation following state:=Forall(single_barrier_exact_wait operation following)(collective_threads state).

Theorem initialize_barriers_exact_wait_pool :forall settings capabilities body participants memory initial operation following,
 initialize_barriers settings capabilities body participants memory=Returned initial ->single_barrier_wait_pool operation following initial.
Proof.
 intros settings capabilities body participants memory initial operation following Initialized.
 unfold single_barrier_wait_pool;rewrite(initialize_barriers_pool _ _ _ _ _ _ Initialized).
 apply Forall_map;apply Forall_forall;intros participant Member wait Wait;discriminate.
Qed.

Theorem actual_single_barrier_pre_wait_control :forall operation following settings capabilities thread memory next final,
 single_barrier_pre_thread operation following thread ->step_collective_thread settings capabilities thread memory=Returned(next,final) ->
 single_barrier_exact_wait operation following next.
Proof.
 intros operation following settings capabilities [[context control]generation wait]memory next final[Generation Before]Step waiting Wait.
 cbn[collective_generation]in Generation;subst generation.
 unfold step_collective_thread in Step;cbn[collective_thread thread_context collective_wait thread_state]in Step.
 destruct(check_bound_launch_context _ _ _)as[[]|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate.
 destruct wait as[old|];[discriminate|].
 destruct Before as[[None Before]|[old[Some Shape]]];[|discriminate].
 destruct control as[expected types region env rest|];[|inversion Before].
 destruct region as[kind ids|instruction following0].
 - destruct(step_thread _ _ _ _ _)as[[active written]|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate;inversion Step;subst;discriminate.
 - destruct instruction.
   all:try(destruct(step_thread _ _ _ _ _)as[[active written]|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate;inversion Step;subst;discriminate).
   destruct(single_barrier_before_arrival _ _ _ _ _ _ _ _ _ Before)as[Operation[Operands[Following[Expected[Types Rest]]]]];subst.
   destruct(_&&_);[|discriminate];inversion Step;subst;cbn[collective_wait]in Wait;inversion Wait;subst;exists env;split;reflexivity.
Qed.

Lemma release_thread_exact_wait :forall operation following block thread,
 single_barrier_exact_wait operation following thread ->single_barrier_exact_wait operation following(release_thread block thread).
Proof.
 intros operation following block thread Cap wait Wait;unfold release_thread in Wait|-*.
 destruct(N.eqb _ _);[destruct(collective_wait thread)eqn:Waiting;[discriminate|]|];apply Cap;exact Wait.
Qed.

Theorem single_barrier_wait_pool_step :forall operation following state action next events,
 single_barrier_pool operation following state ->single_barrier_wait_pool operation following state ->
 traced_action action state=Returned(next,events) ->single_barrier_wait_pool operation following next.
Proof.
 intros operation following state[index|index]next events Pool WaitPool Step.
 - destruct(traced_advance_origin _ _ _ _ Step)as[thread[after[memory[observation[At[Local[Access[Next Events]]]]]]]].
   assert(One:if single_barrier_released(block_of_thread thread)(collective_publications state)
     then single_barrier_post_thread thread else single_barrier_pre_thread operation following thread).
   { apply(proj1(Forall_forall _ _)Pool);eapply nth_error_In;exact At. }
   subst next;cbn[single_barrier_wait_pool with_collective collective_threads];apply single_barrier_replace_Forall;[exact WaitPool|].
   destruct(single_barrier_released _ _).
   + pose proof(single_barrier_post_step _ _ _ _ _ _ One Local)as[_[None _]];intros wait Wait;congruence.
   + eapply actual_single_barrier_pre_wait_control;eassumption.
 - destruct(traced_release_origin _ _ _ _ Step)as[thread[wait[At[Wait[Guards[AllWait[Next Events]]]]]]].
   subst next;cbn[single_barrier_wait_pool released_state with_collective collective_threads].
   apply Forall_map;apply Forall_forall;intros peer Member;apply release_thread_exact_wait.
   apply(proj1(Forall_forall _ _)WaitPool);exact Member.
Qed.

Theorem single_barrier_wait_pool_reachable :forall operation following initial state,
 fixed_views_region following=true ->single_barrier_pool operation following initial ->single_barrier_wait_pool operation following initial ->
 reachable_collective initial state ->single_barrier_wait_pool operation following state.
Proof.
 intros operation following initial state Fixed Pool WaitPool Reach;induction Reach;[exact WaitPool|].
 eapply single_barrier_wait_pool_step;[eapply single_barrier_pool_reachable;eassumption|exact IHReach|exact H].
Qed.
