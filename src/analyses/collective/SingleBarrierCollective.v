(** * Uniform waiting for every interleaving of one unconditional barrier.
    A block moves from its unique pending barrier to its barrier-free suffix
    only when the actual collective release succeeds. *)
From Stdlib Require Import Lists.List Bool.Bool NArith.NArith.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Barrier.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep Interleaving Barrier FixedViews Trace Progress
  CollectiveRank OperationalCommutation BlockCommutation.
From Kcert.Analyses Require Import collective.SingleBarrierControl.
Import ListNotations.
Definition single_barrier_token operation:barrier_occurrence:=
  {|occurrence_site:=barrier_site operation;occurrence_loops:=[];occurrence_generation:=0|}.
Definition single_barrier_wait_shape operation following wait :=
  wait_occurrence wait=single_barrier_token operation /\exists env,wait_resume wait=ThreadRunning ReturnExit[]following env FinishThread.
Definition single_barrier_pre_thread operation following thread :=
  collective_generation thread=0%N /\
  ((collective_wait thread=None /\single_barrier_before operation following(thread_state(collective_thread thread))) \/
    exists wait,collective_wait thread=Some wait /\single_barrier_wait_shape operation following wait).
Definition single_barrier_post_thread thread :=
  collective_generation thread=1%N /\collective_wait thread=None /\control_views(fun _=>True)(thread_state(collective_thread thread)).
Definition single_barrier_released block publications :=existsb(fun publication=>N.eqb(publication_block publication)block)publications.
Definition single_barrier_pool operation following state :=
  Forall(fun thread=>if single_barrier_released(block_of_thread thread)(collective_publications state)
    then single_barrier_post_thread thread else single_barrier_pre_thread operation following thread)(collective_threads state).
Lemma single_barrier_all_binding_views : forall env,environment_views(fun _=>True)env.
Proof. intros env id binding Lookup;destruct binding;exact I. Qed.

Theorem single_barrier_pre_step : forall operation following settings capabilities thread memory next final,
  single_barrier_pre_thread operation following thread ->step_collective_thread settings capabilities thread memory=Returned(next,final) ->
  single_barrier_pre_thread operation following next.
Proof.
  intros operation following settings capabilities [[context control] generation wait] memory next final [Generation Before] Step.
  cbn [collective_generation]in Generation;subst generation.
  unfold step_collective_thread in Step;cbn [collective_thread thread_context collective_wait thread_state]in Step.
  destruct(check_bound_launch_context _ _ _)as [[]|reason| |reason|reason];cbn [bind_execution]in Step;try discriminate.
  destruct wait as [wait|].
  - discriminate.
  - destruct Before as [[None Before]|[wait[Some Shape]]];[|discriminate].
    destruct control as [expected types region env rest|];[|inversion Before].
    destruct region as [kind ids|instruction region].
    + destruct(step_thread _ _ _ _ _)as [[active written]|reason| |reason|reason]eqn:E;cbn [bind_execution]in Step;try discriminate.
      inversion Step;subst;split;[reflexivity|];left;split;[reflexivity|eapply single_barrier_before_step;eassumption].
    + destruct instruction.
      all:try(destruct(step_thread _ _ _ _ _)as [[active written]|reason| |reason|reason]eqn:E;
        cbn [bind_execution]in Step;try discriminate;inversion Step;subst;split;[reflexivity|];left;
        split;[reflexivity|eapply single_barrier_before_step;eassumption]).
      destruct(single_barrier_before_arrival _ _ _ _ _ _ _ _ _ Before)as [Operation[Operands[Region[Expected[Types Rest]]]]];
        subst operation0 operands region expected types rest.
      destruct(_&&_);[|discriminate]. inversion Step;subst;split;[reflexivity|];right.
      eexists;split;[reflexivity|];split;[reflexivity|];eexists;reflexivity.
Qed.
Theorem single_barrier_post_step : forall settings capabilities thread memory next final,
  single_barrier_post_thread thread ->step_collective_thread settings capabilities thread memory=Returned(next,final) ->
  single_barrier_post_thread next.
Proof.
  intros settings capabilities [[context control] generation wait] memory next final [Generation[None Views]]Step.
  cbn [collective_generation collective_wait collective_thread thread_state]in Generation,None,Views;subst generation wait.
  unfold step_collective_thread in Step;cbn [collective_thread thread_context collective_wait thread_state]in Step.
  destruct(check_bound_launch_context _ _ _)as [[]|reason| |reason|reason];cbn [bind_execution]in Step;try discriminate.
  destruct control as [expected types region env rest|].
  - destruct region as [kind ids|instruction region].
    + destruct(step_thread _ _ _ _ _)as [[active written]|reason| |reason|reason]eqn:E;cbn [bind_execution]in Step;try discriminate.
      inversion Step;subst;split;[reflexivity|];split;[reflexivity|eapply step_thread_views;eassumption].
    + assert(Fixed:fixed_views_instruction instruction=true).
      { destruct Views as [Region Views];cbn [fixed_views_region]in Region;apply Bool.andb_true_iff in Region;tauto. }
      destruct instruction;cbn [fixed_views_instruction]in Fixed;try discriminate.
      all: (destruct(step_thread _ _ _ _ _)as [[active written]|reason| |reason|reason]eqn:E;cbn [bind_execution]in Step;try discriminate;
        inversion Step;subst;split;[reflexivity|];split;[reflexivity|eapply step_thread_views;eassumption]).
  - destruct(step_thread _ _ _ _ _)as [[active written]|reason| |reason|reason]eqn:E;cbn [bind_execution]in Step;try discriminate.
    inversion Step;subst;split;[reflexivity|];split;[reflexivity|eapply step_thread_views;eassumption].
Qed.
Lemma single_barrier_release_thread : forall operation following thread wait,
  fixed_views_region following=true ->single_barrier_pre_thread operation following thread ->
  collective_wait thread=Some wait ->single_barrier_post_thread(release_thread(block_of_thread thread)thread).
Proof.
  intros operation following thread wait Fixed [Generation Before]Wait.
  destruct Before as [[None Before]|[actual[Some[Occurrence[env Resume]]]]];[congruence|].
  assert(actual=wait)by congruence;subst actual.
  unfold release_thread;rewrite N.eqb_refl,Wait;cbn [single_barrier_post_thread collective_generation collective_wait collective_thread thread_state].
  rewrite Generation,Resume;split;[reflexivity|];split;[reflexivity|].
  split;[exact Fixed|];split;[apply single_barrier_all_binding_views|exact I].
Qed.
Lemma single_barrier_released_cons : forall block publication publications,
  single_barrier_released block(publication::publications)=N.eqb(publication_block publication)block||single_barrier_released block publications.
Proof. reflexivity. Qed.
Lemma single_barrier_replace_Forall : forall(A:barrier_thread->Prop)threads index next,
  Forall A threads ->A next ->Forall A(replace_collective index next threads).
Proof.
  intros A threads;induction threads as [|thread rest IH];intros [|index] next All One;cbn;[constructor|constructor| |].
  - inversion All;subst;constructor;assumption.
  - inversion All;subst;constructor;[assumption|apply IH;assumption].
Qed.
Theorem single_barrier_pool_step : forall operation following state action next events,
  fixed_views_region following=true ->single_barrier_pool operation following state ->traced_action action state=Returned(next,events) ->
  single_barrier_pool operation following next.
Proof.
  intros operation following state [index|index] next events Fixed All Step.
  - destruct(traced_advance_origin _ _ _ _ Step)as [thread[after[memory[observation[At[Local[Access[Next Events]]]]]]]].
    assert(One:(if single_barrier_released(block_of_thread thread)(collective_publications state)
      then single_barrier_post_thread thread else single_barrier_pre_thread operation following thread)).
    { apply(proj1(Forall_forall _ _)All);eapply nth_error_In;exact At. }
    assert(Block:block_of_thread after=block_of_thread thread).
    { unfold block_of_thread;rewrite(step_collective_context _ _ _ _ _ _ Local);reflexivity. }
    subst next;cbn [single_barrier_pool with_collective collective_threads collective_publications].
    apply single_barrier_replace_Forall;[exact All|];rewrite Block.
    destruct(single_barrier_released _ _);[eapply single_barrier_post_step|eapply single_barrier_pre_step];eassumption.
  - destruct(traced_release_origin _ _ _ _ Step)as [thread[wait[At[Wait[Guards[AllWait[Next Events]]]]]]].
    assert(One:(if single_barrier_released(block_of_thread thread)(collective_publications state)
      then single_barrier_post_thread thread else single_barrier_pre_thread operation following thread)).
    { apply(proj1(Forall_forall _ _)All);eapply nth_error_In;exact At. }
    assert(Unreleased:single_barrier_released(block_of_thread thread)(collective_publications state)=false).
    { destruct(single_barrier_released _ _)eqn:E;[|reflexivity]. destruct One as [_ [None _]];congruence. }
    subst next;cbn [single_barrier_pool released_state with_collective collective_threads collective_publications].
    apply Forall_map;apply Forall_forall;intros peer In.
    cbn [released_state with_collective collective_publications].
    rewrite release_thread_block,single_barrier_released_cons;cbn [release_publication publication_block].
    destruct(N.eqb(block_of_thread thread)(block_of_thread peer))eqn:Same.
    + apply N.eqb_eq in Same;cbn [orb].
      assert(PeerWait:exists waiting,collective_wait peer=Some waiting).
      { apply forallb_forall with(x:=peer)in AllWait.
        - destruct(waiting_matches_sound _ _ AllWait)as [waiting[Some _]];eauto.
        - apply filter_In;split;[exact In|rewrite <-Same;apply N.eqb_refl]. }
      destruct PeerWait as [waiting Some].
      rewrite Same;apply single_barrier_release_thread with operation following waiting;[exact Fixed| |exact Some].
      apply(proj1(Forall_forall _ _)All)in In;rewrite <-Same,Unreleased in In;exact In.
    + apply N.eqb_neq in Same;cbn [orb].
      rewrite release_thread_other_block by congruence.
      apply(proj1(Forall_forall _ _)All);exact In.
Qed.
Theorem single_barrier_pool_reachable : forall operation following initial state,
  fixed_views_region following=true ->single_barrier_pool operation following initial ->reachable_collective initial state ->
  single_barrier_pool operation following state.
Proof.
  intros operation following initial state Fixed Initial Reach;induction Reach;[exact Initial|].
  eapply single_barrier_pool_step;eassumption.
Qed.
Theorem single_barrier_pool_uniform : forall operation following state,
  single_barrier_pool operation following state ->collective_uniform state.
Proof.
  intros operation following state All thread wait In Wait peer Peer.
  assert(Thread:(if single_barrier_released(block_of_thread thread)(collective_publications state)
    then single_barrier_post_thread thread else single_barrier_pre_thread operation following thread)).
  { apply(proj1(Forall_forall _ _)All);exact In. }
  apply filter_In in Peer as [InPeer Block];apply N.eqb_eq in Block.
  assert(Other:(if single_barrier_released(block_of_thread thread)(collective_publications state)
    then single_barrier_post_thread peer else single_barrier_pre_thread operation following peer)).
  { rewrite <-Block;apply(proj1(Forall_forall _ _)All);exact InPeer. }
  destruct(single_barrier_released _ _).
  - destruct Thread as [_ [None _]];congruence.
  - destruct Thread as [Generation [[None Before]|[actual[Some[Occurrence Resume]]]]];[congruence|].
    assert(actual=wait)by congruence;subst actual.
    destruct Other as [PeerGeneration [[None Before]|[other[OtherSome[OtherOccurrence OtherResume]]]]].
    + right;split;[exact None|eapply single_barrier_before_unfinished;exact Before].
    + left;unfold waiting_matches;rewrite OtherSome,Occurrence,OtherOccurrence,PeerGeneration;
      unfold single_barrier_token,occurrence_eqb;cbn;rewrite N.eqb_refl;reflexivity.
Qed.
Theorem single_barrier_reachable_uniform : forall operation following initial state,
  fixed_views_region following=true ->single_barrier_pool operation following initial ->reachable_collective initial state ->collective_uniform state.
Proof. intros;eapply single_barrier_pool_uniform;eapply single_barrier_pool_reachable;eassumption. Qed.
