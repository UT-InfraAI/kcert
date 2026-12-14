(** * Phase plans computed from actual thread runs.
    Each thread runs from its phase start until it reaches a barrier or finishes.
    The block's next frozen memory applies the phase writes of its threads, and the
    next phase starts after the barrier. Runs are deterministic, so any actual
    barrier-free run to a stop is the computed one. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier AccessEvents Trace.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan PhaseInvariant.
Import ListNotations.

Definition at_stop control := match control with
  | ThreadFinished=>true | ThreadRunning _ _ (RegionDo (BarrierInstruction _ _) _) _ _=>true | _=>false end.

Fixpoint run_to_stop fuel iw cfg context control memory : option (list (option byte_access_event)*thread_control*byte_memory) :=
  if at_stop control then Some ([],control,memory) else
  match fuel with
  | O=>None
  | S rest=>match step_thread iw cfg context control memory,thread_access iw cfg context control memory with
    | Returned (next,next_memory),Returned observation=>match run_to_stop rest iw cfg context next next_memory with
      | Some (steps,stop,final)=>Some (observation::steps,stop,final) | None=>None end
    | _,_=>None end end.

Theorem run_to_stop_sound : forall fuel iw cfg context control memory steps stop final,
  run_to_stop fuel iw cfg context control memory=Some (steps,stop,final) ->
  phase_run iw cfg context control memory steps stop final /\ at_stop stop=true.
Proof.
  induction fuel as [|fuel IH];intros iw cfg context control memory steps stop final Run;cbn [run_to_stop] in Run.
  - destruct (at_stop control) eqn:Stop;[injection Run as <- <- <-;split;[constructor|exact Stop]|discriminate].
  - destruct (at_stop control) eqn:Stop;[injection Run as <- <- <-;split;[constructor|exact Stop]|].
    destruct (step_thread _ _ _ _ _) as [[next next_memory]|reason| |reason|reason] eqn:Step;try discriminate.
    destruct (thread_access _ _ _ _ _) as [observation|reason| |reason|reason] eqn:Access;try discriminate.
    destruct (run_to_stop fuel _ _ _ _ _) as [[[later middle] last]|] eqn:Rest;[|discriminate].
    injection Run as <- <- <-;destruct (IH _ _ _ _ _ _ _ _ Rest) as [Tail Stopped];split;[econstructor;eassumption|exact Stopped].
Qed.

Lemma stepping_not_stop : forall iw cfg context control memory result,
  step_thread iw cfg context control memory=Returned result -> at_stop control=false.
Proof.
  intros iw cfg context control memory result Step;destruct control as [expected types region env continuation|].
  - destruct region as [kind ids|instruction following];[reflexivity|].
    destruct instruction;try reflexivity;exfalso;eapply step_thread_not_barrier;exact Step.
  - exfalso;eapply step_thread_not_finished;exact Step.
Qed.

Theorem run_to_stop_complete : forall iw cfg context control memory steps stop final fuel,
  phase_run iw cfg context control memory steps stop final -> at_stop stop=true -> (length steps<=fuel)%nat ->
  run_to_stop fuel iw cfg context control memory=Some (steps,stop,final).
Proof.
  intros iw cfg context control memory steps stop final fuel Run;revert fuel;induction Run;intros fuel Stop Bound.
  - destruct fuel;cbn [run_to_stop];rewrite Stop;reflexivity.
  - destruct fuel as [|fuel];[cbn in Bound;lia|].
    cbn [run_to_stop];rewrite (stepping_not_stop _ _ _ _ _ _ H),H,H0.
    rewrite (IHRun fuel Stop ltac:(cbn in Bound;lia));reflexivity.
Qed.

Definition resume_after control := match control with
  | ThreadRunning expected types (RegionDo (BarrierInstruction _ _) following) env continuation=>
      ThreadRunning expected types following env continuation
  | other=>other end.

Section Build.
Variable settings:interleaving_settings.
Variable threads:list barrier_thread.
Variable memory:byte_memory.
Variable fuel:nat.
Local Notation iw:=(launch_index_width (settings_limits settings)).
Local Notation cfg:=(settings_memory settings).

Definition thread_at index := nth_error threads index.
Definition context_at index := match thread_at index with
  | Some thread=>plan_context settings thread | None=>LogicalContext {|context_block:=0;context_thread:=0|} end.
Definition block_at index := match thread_at index with Some thread=>block_of_thread thread | None=>0%N end.
Definition initial_at index := match thread_at index with Some thread=>thread_state (collective_thread thread) | None=>ThreadFinished end.

Definition run_result starts frozens index :=
  run_to_stop fuel iw cfg (context_at index) (starts index) (frozens (block_at index)).
Definition result_steps (result:option (list (option byte_access_event)*thread_control*byte_memory)) :=
  match result with Some (steps,_,_)=>steps | None=>[] end.
Definition result_stop (result:option (list (option byte_access_event)*thread_control*byte_memory)) :=
  match result with Some (_,stop,_)=>stop | None=>ThreadFinished end.
Definition built_events starts frozens block :=
  pool_events (fun index thread=>if N.eqb (block_of_thread thread) block then
    run_events (result_steps (run_result starts frozens index)) else []) 0 threads.

Fixpoint built (phase:nat) : (nat->thread_control)*(N->byte_memory) :=
  match phase with
  | O=>(initial_at,fun _=>memory)
  | S earlier=>let '(starts,frozens):=built earlier in
      (fun index=>resume_after (result_stop (run_result starts frozens index)),
       fun block=>apply_writes (frozens block) (built_events starts frozens block))
  end.
Definition built_start index phase := fst (built phase) index.
Definition built_frozen block phase := snd (built phase) block.
Definition built_steps index phase := result_steps (run_result (fst (built phase)) (snd (built phase)) index).
Definition built_stop index phase := result_stop (run_result (fst (built phase)) (snd (built phase)) index).

Definition built_plan phases sites loops : phase_plan := {|
  plan_phases:=phases;plan_site:=sites;plan_loops:=loops;
  plan_start:=built_start;plan_steps:=built_steps;plan_stop:=built_stop |}.

Lemma context_at_found : forall index thread,nth_error threads index=Some thread -> context_at index=plan_context settings thread.
Proof. intros index thread Found;unfold context_at,thread_at;rewrite Found;reflexivity. Qed.
Lemma block_at_found : forall index thread,nth_error threads index=Some thread -> block_at index=block_of_thread thread.
Proof. intros index thread Found;unfold block_at,thread_at;rewrite Found;reflexivity. Qed.

Theorem built_frozen_agrees : forall phases sites loops block phase,
  frozen threads memory (built_plan phases sites loops) block phase=built_frozen block phase.
Proof.
  intros phases sites loops block phase;induction phase as [|phase IH];[reflexivity|].
  cbn [frozen];rewrite IH;unfold built_frozen;destruct (built phase) as [starts frozens] eqn:Built.
  cbn [built];rewrite Built;cbn [snd];f_equal;unfold block_events,built_events;apply pool_events_ext;intros index thread Found;cbn [Nat.add].
  cbn [plan_steps built_plan];unfold built_steps;rewrite Built;reflexivity.
Qed.

Lemma built_start_succ : forall index phase,
  built_start index (S phase)=resume_after (built_stop index phase).
Proof. intros;unfold built_start,built_stop;cbn [built];destruct (built phase);reflexivity. Qed.

(** Every thread has a complete run to a stop at every phase of its block. *)
Definition thread_runs_complete phases := forall index thread phase,nth_error threads index=Some thread ->
  (phase<=phases (block_of_thread thread))%nat -> exists steps stop final,
    run_result (fst (built phase)) (snd (built phase)) index=Some (steps,stop,final).

Theorem built_run : forall phases sites loops index thread phase,
  thread_runs_complete phases -> nth_error threads index=Some thread -> (phase<=phases (block_of_thread thread))%nat ->
  exists final_memory,phase_run iw cfg (plan_context settings thread) (built_start index phase)
    (frozen threads memory (built_plan phases sites loops) (block_of_thread thread) phase)
    (built_steps index phase) (built_stop index phase) final_memory.
Proof.
  intros phases sites loops index thread phase Complete Found Bound.
  destruct (Complete index thread phase Found Bound) as [steps [stop [final Result]]].
  pose proof (run_to_stop_sound _ _ _ _ _ _ _ _ _ Result) as [Run _].
  exists final;rewrite built_frozen_agrees;unfold built_steps,built_stop,built_start,built_frozen;rewrite Result;cbn.
  rewrite (context_at_found _ _ Found),(block_at_found _ _ Found) in Run;exact Run.
Qed.
End Build.
