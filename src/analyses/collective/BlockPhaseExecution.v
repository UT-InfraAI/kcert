(** * Actual ordinary-prefix and uniform barrier phase execution.
    Successful thread steps cannot execute collective barriers. They can stop
    at a barrier suffix without imposing a fixed-views restriction on it. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace
  AccessEvents OperationalCommutation LaunchCoverage.
From Kcert.Analyses Require Import collective.CollectiveThreadExecution collective.CollectivePoolExecution.
Import ListNotations.
Definition phase_thread context control generation:barrier_thread:=
  {|collective_thread:={|thread_context:=context;thread_state:=control|};collective_generation:=generation;collective_wait:=None|}.
Lemma phase_thread_successful_step : forall settings capabilities context control memory next after generation,
  check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt ->
  step_thread(launch_index_width(settings_limits settings))(settings_memory settings)
    (PhysicalContext(settings_limits settings)context)control memory=Returned(next,after) ->
  step_collective_thread settings capabilities(phase_thread context control generation)memory=
    Returned(phase_thread context next generation,after).
Proof.
  intros settings capabilities context control memory next after generation Bound Step.
  unfold step_collective_thread;cbn [phase_thread collective_thread thread_context collective_wait];rewrite Bound;
    cbn [bind_execution collective_thread thread_state].
  destruct control as [expected types region env k|];[destruct region as [kind ids|instruction following]|];
    try(rewrite Step;reflexivity).
  destruct instruction;try(rewrite Step;reflexivity).
  unfold step_thread in Step;destruct(check_execution_context _ _)as [[]|reason| |reason|reason];cbn [bind_execution]in Step;try discriminate;
  unfold eval_instruction_in_context in Step;destruct(check_execution_context _ _)as [[]|reason| |reason|reason];
    cbn [bind_execution]in Step;discriminate.
Qed.
Theorem phase_thread_execution_embed : forall settings capabilities context control memory final final_memory generation,
  thread_execution(launch_index_width(settings_limits settings))(settings_memory settings)
    (PhysicalContext(settings_limits settings)context)control memory final final_memory ->
  check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt ->
  forall state index,collective_settings state=settings ->collective_capabilities state=capabilities ->collective_memory state=memory ->
  nth_error(collective_threads state)index=Some(phase_thread context control generation) ->exists schedule events,
  run_trace schedule state=Returned(with_collective state(replace_collective index(phase_thread context final generation)(collective_threads state))
    final_memory(collective_publications state),events).
Proof.
  intros settings capabilities context control memory final final_memory generation Execution;
  induction Execution;intros Bound state index Settings Capabilities Memory Thread.
  - exists [],[];cbn [run_trace];rewrite(replace_collective_same _ _ _ Thread),<-Memory,with_collective_same;reflexivity.
  - destruct(step_thread_access_exists _ _ _ _ _ _ _ H)as [observation Access].
    assert(Collective:step_collective_thread settings capabilities(phase_thread context control generation)memory=
      Returned(phase_thread context middle generation,next_memory)).
    { eapply phase_thread_successful_step;eassumption. }
    assert(Advance:traced_action(AdvanceThread index)state=Returned
      (with_collective state(replace_collective index(phase_thread context middle generation)(collective_threads state))
        next_memory(collective_publications state),observation_events observation)).
    { eapply traced_advance_construct;[exact Thread|rewrite Settings,Capabilities,Memory;exact Collective|
        unfold collective_access;cbn [phase_thread collective_thread thread_context thread_state];rewrite Settings,Memory;exact Access]. }
    destruct(IHExecution Bound(with_collective state(replace_collective index(phase_thread context middle generation)(collective_threads state))
      next_memory(collective_publications state))index)as [schedule [events Rest]];try assumption;try reflexivity.
    + eapply replace_collective_lookup;exact Thread.
    + exists(AdvanceThread index::schedule),(observation_events observation++events);
      cbn [run_trace];rewrite Advance;cbn [bind_execution];rewrite Rest;cbn [bind_execution];
      cbn [with_collective collective_threads collective_publications];rewrite replace_collective_overwrite;reflexivity.
Qed.
Definition phase_barrier operation following context env generation:=
  phase_thread context(ThreadRunning ReturnExit [](RegionDo(BarrierInstruction operation [])following)env FinishThread)generation.
Definition phase_arrived operation following context env generation:barrier_thread:=
  {|collective_thread:=collective_thread(phase_barrier operation following context env generation);
    collective_generation:=generation;
    collective_wait:=Some{|wait_occurrence:={|occurrence_site:=barrier_site operation;occurrence_loops:=[];occurrence_generation:=generation|};
      wait_resume:=ThreadRunning ReturnExit []following env FinishThread|}|}.
Definition phase_arrival_schedule start count:=map AdvanceThread(seq start count).
Theorem phase_complete_arrivals : forall settings capabilities operation following generation pairs,
  barrier_capabilities_check capabilities=true ->barrier_declaration_check operation=true ->
  Forall(fun pair=>check_bound_launch_context(settings_limits settings)(settings_shape settings)(fst pair)=Returned tt)pairs ->
  forall state prefix suffix,collective_settings state=settings ->collective_capabilities state=capabilities ->
  collective_threads state=prefix++map(fun pair=>phase_barrier operation following(fst pair)(snd pair)generation)pairs++suffix ->
  run_trace(phase_arrival_schedule(List.length prefix)(List.length pairs))state=
    Returned(with_collective state(prefix++map(fun pair=>phase_arrived operation following(fst pair)(snd pair)generation)pairs++suffix)
      (collective_memory state)(collective_publications state),[]).
Proof.
  intros settings capabilities operation following generation pairs Capabilities Declaration Contexts;
  induction Contexts as [|[context env]pairs Bound Contexts IH];intros state prefix suffix Settings Caps Threads.
  - cbn [map app]in Threads;cbn [phase_arrival_schedule seq map run_trace app];rewrite <-Threads,with_collective_same;reflexivity.
  - assert(Thread:nth_error(collective_threads state)(List.length prefix)=Some(phase_barrier operation following context env generation)).
    { rewrite Threads;apply nth_error_at_prefix. }
    assert(Step:step_collective_thread settings capabilities(phase_barrier operation following context env generation)(collective_memory state)=
      Returned(phase_arrived operation following context env generation,collective_memory state)).
    { exact(step_collective_arrival settings capabilities(phase_barrier operation following context env generation)
      (collective_memory state)ReturnExit []operation following env FinishThread Bound eq_refl eq_refl Capabilities Declaration). }
    assert(Advance:traced_action(AdvanceThread(List.length prefix))state=
      Returned(with_collective state(prefix++phase_arrived operation following context env generation::
        map(fun pair=>phase_barrier operation following(fst pair)(snd pair)generation)pairs++suffix)
        (collective_memory state)(collective_publications state),[])).
    { pose proof(traced_advance_construct _ _ _ _ _ None Thread
        ltac:(rewrite Settings,Caps;exact Step)ltac:(reflexivity))as H;
      rewrite Threads in H;cbn [map app fst snd]in H;rewrite replace_collective_at_prefix in H;exact H. }
    unfold phase_arrival_schedule;cbn [List.length seq map run_trace];rewrite Advance;cbn [bind_execution].
    set(middle:=with_collective state(prefix++phase_arrived operation following context env generation::
      map(fun pair=>phase_barrier operation following(fst pair)(snd pair)generation)pairs++suffix)
      (collective_memory state)(collective_publications state)).
    assert(Rest:run_trace(phase_arrival_schedule(List.length(prefix++[phase_arrived operation following context env generation]))(List.length pairs))middle=
      Returned(with_collective middle((prefix++[phase_arrived operation following context env generation])++
        map(fun pair=>phase_arrived operation following(fst pair)(snd pair)generation)pairs++suffix)
        (collective_memory middle)(collective_publications middle),[])).
    { apply IH;[cbn [middle with_collective collective_settings];exact Settings|cbn [middle with_collective collective_capabilities];exact Caps|
      unfold middle;cbn;rewrite <-app_assoc;reflexivity]. }
    unfold phase_arrival_schedule in Rest;rewrite length_app in Rest;cbn [List.length]in Rest;replace(List.length prefix+1)%nat with(S(List.length prefix))in Rest by lia.
    fold middle;rewrite Rest;unfold middle;rewrite with_collective_overwrite;cbn [with_collective collective_memory collective_publications];
    rewrite <-app_assoc;reflexivity.
Qed.
Definition phase_publication operation generation block(pairs:list(launch_context*runtime_environment)):barrier_publication:=
  {|publication_block:=block;publication_occurrence:={|occurrence_site:=barrier_site operation;occurrence_loops:=[];occurrence_generation:=generation|};
    publication_participants:=map(fun pair=>physical_access_context(fst pair))pairs|}.
Lemma phase_arrived_owners : forall operation following generation pairs,
  collective_owners(map(fun pair=>phase_arrived operation following(fst pair)(snd pair)generation)pairs)=
    map(fun pair=>physical_access_context(fst pair))pairs.
Proof. intros;unfold collective_owners,pool_owners;rewrite !map_map;reflexivity. Qed.
Lemma phase_arrived_participants : forall operation following generation block pairs,
  Forall(fun pair=>context_block(physical_access_context(fst pair))=block)pairs ->
  block_participants block(map(fun pair=>phase_arrived operation following(fst pair)(snd pair)generation)pairs)=
    map(fun pair=>phase_arrived operation following(fst pair)(snd pair)generation)pairs.
Proof.
  intros operation following generation block pairs H;unfold block_participants;induction H;cbn [map filter];[reflexivity|].
  rewrite IHForall;unfold block_of_thread;cbn [phase_arrived phase_barrier phase_thread collective_thread thread_context];rewrite H,N.eqb_refl;reflexivity.
Qed.
Lemma phase_waiting_matches : forall operation following generation pairs,
  forallb(waiting_matches{|occurrence_site:=barrier_site operation;occurrence_loops:=[];occurrence_generation:=generation|})
    (map(fun pair=>phase_arrived operation following(fst pair)(snd pair)generation)pairs)=true.
Proof.
  intros;apply forallb_forall;intros thread Hin;apply in_map_iff in Hin as [pair [<- _]];
  unfold waiting_matches,occurrence_eqb;cbn [phase_arrived collective_wait wait_occurrence];rewrite !N.eqb_refl;reflexivity.
Qed.
Theorem phase_complete_release : forall state operation following generation block pairs,
  pairs<>[] ->barrier_capabilities_check(collective_capabilities state)=true ->
  Forall(fun pair=>context_block(physical_access_context(fst pair))=block)pairs ->
  block_completeb(settings_shape(collective_settings state))block(map(fun pair=>physical_access_context(fst pair))pairs)=true ->
  collective_threads state=map(fun pair=>phase_arrived operation following(fst pair)(snd pair)generation)pairs ->
  traced_action(ReleaseBlock 0)state=Returned
    (with_collective state(map(release_thread block)(collective_threads state))(collective_memory state)
      (phase_publication operation generation block pairs::collective_publications state),
      [PublicationEvent(phase_publication operation generation block pairs)]).
Proof.
  intros state operation following generation block pairs Nonempty Capabilities Blocks Complete Threads;
  destruct pairs as [|[context env]rest];[contradiction|].
  pose proof(Forall_inv Blocks) as Head.
  assert(Release:release_block 0 state=Returned
    (with_collective state(map(release_thread block)(collective_threads state))(collective_memory state)
      (phase_publication operation generation block((context,env)::rest)::collective_publications state))).
  { unfold release_block;rewrite Threads;cbn [map nth_error phase_arrived collective_wait wait_occurrence phase_barrier phase_thread collective_thread thread_context];
    cbn [fst snd];
    assert(Block:block_of_thread(phase_arrived operation following context env generation)=block)
      by(exact Head);rewrite Block,Capabilities.
    change(phase_arrived operation following context env generation::map(fun pair=>phase_arrived operation following(fst pair)(snd pair)generation)rest)
      with(map(fun pair=>phase_arrived operation following(fst pair)(snd pair)generation)((context,env)::rest)).
    rewrite(phase_arrived_participants _ _ _ _ _ Blocks),phase_arrived_owners,Complete,phase_waiting_matches;
    unfold phase_publication;reflexivity. }
  unfold traced_action;cbn [collective_action];rewrite Release;reflexivity.
Qed.
Theorem phase_release_resumes_all : forall operation following generation block pairs,
  Forall(fun pair=>context_block(physical_access_context(fst pair))=block)pairs ->
  map(release_thread block)(map(fun pair=>phase_arrived operation following(fst pair)(snd pair)generation)pairs)=
    map(fun pair=>phase_thread(fst pair)(ThreadRunning ReturnExit []following(snd pair)FinishThread)(N.succ generation))pairs.
Proof.
  intros operation following generation block pairs H;induction H;cbn [map];[reflexivity|].
  rewrite IHForall;unfold release_thread;cbn [phase_arrived collective_wait];unfold block_of_thread;
    cbn [phase_arrived phase_barrier phase_thread collective_thread thread_context];rewrite H,N.eqb_refl;reflexivity.
Qed.

Theorem phase_complete_release_from_full_launch : forall state operation following generation block pairs,
  launch_pool_complete state ->pairs<>[] ->
  Forall(fun pair=>context_block(physical_access_context(fst pair))=block)pairs ->
  (Z.of_N block<dimensions_volume(launch_grid(settings_shape(collective_settings state))))%Z ->
  collective_threads state=map(fun pair=>phase_arrived operation following(fst pair)(snd pair)generation)pairs ->
  traced_action(ReleaseBlock 0)state=Returned
    (with_collective state(map(release_thread block)(collective_threads state))(collective_memory state)
      (phase_publication operation generation block pairs::collective_publications state),
      [PublicationEvent(phase_publication operation generation block pairs)]).
Proof.
  intros state operation following generation block pairs [[Valid[Blocks Capabilities]][Positive Complete]] Nonempty Owners Bound Threads.
  eapply phase_complete_release;try eassumption.
  apply block_completeb_complete.
  specialize(Complete(N.to_nat block));rewrite N_nat_Z in Complete.
  specialize(Complete Bound);rewrite N2Nat.id in Complete.
  rewrite Threads,phase_arrived_owners in Complete;exact Complete.
Qed.
