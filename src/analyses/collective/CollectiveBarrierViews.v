(** * Descriptor predicates for every actual collective interleaving.
    Arrival saves a valid resume control. Release restores it. No scheduling,
    completed publication, or initialized scratch premise is needed. *)
From Stdlib Require Import Lists.List Bool.Bool NArith.NArith.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep Interleaving Barrier FixedViews Trace Progress
  PhaseAdmission OperationalCommutation BlockCommutation.
From Kcert.Analyses Require Import collective.BarrierViews.
Import ListNotations.
Definition barrier_participant_views P thread :=
  barrier_control_views P (thread_state (collective_thread thread)) /\
  match collective_wait thread with None=>True | Some wait=>barrier_control_views P(wait_resume wait) end.
Definition collective_barrier_views P state := Forall(barrier_participant_views P)(collective_threads state).

Theorem step_collective_thread_barrier_views : forall P settings capabilities thread memory next final,
  barrier_participant_views P thread -> step_collective_thread settings capabilities thread memory=Returned(next,final) ->
  barrier_participant_views P next.
Proof.
  intros P settings capabilities [[context control] generation wait] memory next final [Control Resume] Step.
  unfold step_collective_thread in Step;cbn [collective_thread thread_context collective_wait thread_state] in Step.
  destruct(check_bound_launch_context _ _ _)as [[]|reason| |reason|reason];cbn [bind_execution] in Step;try discriminate.
  destruct wait as [wait|];[discriminate|].
  destruct control as [expected types region env continuation|].
  - destruct region as [kind ids|instruction following].
    + destruct(step_thread _ _ _ _ _)as [[active written]|reason| |reason|reason]eqn:E;cbn [bind_execution]in Step;try discriminate.
      inversion Step;subst;split;[eapply barrier_step_thread_views;eassumption|exact I].
    + destruct instruction.
      all:try(
        destruct(step_thread _ _ _ _ _)as [[active written]|reason| |reason|reason]eqn:E;cbn [bind_execution]in Step;try discriminate;
        inversion Step;subst;split;[eapply barrier_step_thread_views;eassumption|exact I]).
      destruct (_ && _);[|discriminate]. destruct operands;[|discriminate]. inversion Step;subst.
      split;[exact Control|]. destruct Control as [Region[Env Continuation]].
      cbn [barrier_views_region]in Region;apply Bool.andb_true_iff in Region as [_ Following].
      split;[exact Following|];split;assumption.
  - destruct(step_thread _ _ _ _ _)as [[active written]|reason| |reason|reason]eqn:E;cbn [bind_execution]in Step;try discriminate.
    inversion Step;subst;split;[eapply barrier_step_thread_views;eassumption|exact I].
Qed.

Theorem release_thread_barrier_views : forall P block thread,
  barrier_participant_views P thread -> barrier_participant_views P(release_thread block thread).
Proof.
  intros P block thread [Control Resume]. unfold release_thread.
  destruct(N.eqb _ _);[|split;assumption]. destruct(collective_wait thread)as [wait|]eqn:E.
  - cbn [barrier_participant_views collective_thread thread_state collective_wait];split;[exact Resume|exact I].
  - split;[exact Control|rewrite E;exact I].
Qed.
Lemma replace_collective_barrier_views : forall P threads index next,
  Forall(barrier_participant_views P)threads -> barrier_participant_views P next ->
  Forall(barrier_participant_views P)(replace_collective index next threads).
Proof.
  intros P threads;induction threads as [|thread rest IH];intros [|index] next All One;cbn;[constructor|constructor| |].
  - inversion All;subst;constructor;assumption.
  - inversion All;subst;constructor;[assumption|apply IH;assumption].
Qed.
Theorem collective_barrier_views_step : forall P state action next events,
  collective_barrier_views P state ->traced_action action state=Returned(next,events) ->collective_barrier_views P next.
Proof.
  intros P state [index|index] next events All Step.
  - destruct(traced_advance_origin _ _ _ _ Step)as [thread[after[memory[observation[At[Local[Access[Next Events]]]]]]]].
    assert(One:barrier_participant_views P thread).
    { apply(proj1(Forall_forall _ _)All);eapply nth_error_In;exact At. }
    subst next;cbn [collective_barrier_views with_collective collective_threads].
    apply replace_collective_barrier_views;[exact All|eapply step_collective_thread_barrier_views;eassumption].
  - destruct(traced_release_origin _ _ _ _ Step)as [thread[wait[At[Wait[Guards[AllWait[Next Events]]]]]]].
    subst next;cbn [collective_barrier_views released_state with_collective collective_threads].
    apply Forall_map;apply Forall_forall;intros peer In.
    apply release_thread_barrier_views;apply(proj1(Forall_forall _ _)All);exact In.
Qed.
Theorem collective_barrier_views_reachable : forall P initial state,
  collective_barrier_views P initial ->reachable_collective initial state ->collective_barrier_views P state.
Proof.
  intros P initial state Initial Reach;induction Reach;[exact Initial|].
  eapply collective_barrier_views_step;eassumption.
Qed.
Theorem collective_barrier_views_layouts : forall state,
  collective_barrier_views descriptor_injective state ->state_layouts_valid state.
Proof.
  intros state All;apply Forall_forall;intros thread In.
  destruct(proj1(Forall_forall _ _)All thread In)as [Control Resume].
  unfold thread_layouts_valid;destruct(thread_state(collective_thread thread));[|exact I].
  destruct Control as [Region[Env Continuation]].
  intros id view Lookup;exact(Env id(MemrefBinding view)Lookup).
Qed.
Theorem reachable_collective_barrier_layouts : forall initial state,
  collective_barrier_views descriptor_injective initial ->reachable_collective initial state ->state_layouts_valid state.
Proof. intros;eapply collective_barrier_views_layouts;eapply collective_barrier_views_reachable;eassumption. Qed.
