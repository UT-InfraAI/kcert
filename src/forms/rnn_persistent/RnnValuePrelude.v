(** * The phase-0 prelude fact of [rnn_obligations] from a phase plan (milestone 9)

    [rnn_obligations] asks, for the phase-0 launch from the launch memory [M0], that every reachable state is
    [preludes_ok]: a thread whose state is [phase_tail3 0] (prologue done, before sub-phase 1) has the
    environment [Ep i]. [preludes_of_plan] derives it from a valid phase plan of that launch by
    [PhaseCertificate.reachable_invariant] / [thread_lookup] / [thread_progress]: every reachable thread state
    is reached by a prefix of its planned run in its current block phase, from the plan's start state of that
    phase, over the block's frozen memory. What remains is a fact about the plan alone, [PlanPrelude]: every
    such prefix run that ends at [phase_tail3 0] ends with the environment [Ep i]. Stated over an abstract plan
    (the plan is M8's): for M8's plan built from the deterministic runs (prologue ++ sub-phase 1 in block phase
    0), it is [prologue_phase_run] plus determinism of the prefix. *)

From Stdlib Require Import Lists.List Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome StructuredIR RuntimeStructured.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace Progress CollectiveRank
  PhaseAdmission GridRelease.
From Kcert.Analyses Require Import grid.GridStructure grid.GridPhases grid.GridPhaseKernel grid.GridPhasePlan
  phases.PhaseRun phases.PhasePlan phases.PhaseInvariant phases.PhaseCertificate.
Import ListNotations.

Section Prelude.
Variables (spec : persistent_spec) (settings : interleaving_settings) (capabilities : barrier_capabilities)
  (participants : list kernel_participant) (phase_op : nat -> scalar_operation) (Ep : nat -> runtime_environment)
  (M0 : byte_memory) (c0 : barrier_state) (plan : phase_plan).
Hypothesis Init : initialize_barriers settings capabilities (phase_body spec phase_op 0) participants M0 = Returned c0.
Hypothesis Valid : phase_plan_valid (collective_settings c0) (collective_threads c0) (collective_memory c0) plan.
Local Notation S0 := (collective_settings c0).
Local Notation threads := (collective_threads c0).

(** The plan fact: a prefix of a planned run that stops at [phase_tail3 0] stops with the environment [Ep i]. *)
Hypothesis PlanPrelude : forall i th phase steps rest env m,
  nth_error threads i = Some th -> plan_steps plan i phase = steps ++ rest ->
  phase_run (launch_index_width (settings_limits S0)) (settings_memory S0) (plan_context S0 th) (plan_start plan i phase)
    (frozen threads (collective_memory c0) plan (block_of_thread th) phase) steps
    (ThreadRunning ReturnExit [] (phase_tail3 spec phase_op 0) env FinishThread) m ->
  env = Ep i.

Theorem preludes_of_plan : forall c, reachable_collective c0 c -> preludes_ok spec phase_op Ep 0 c.
Proof.
  intros c Reach i u Found _ env State.
  destruct (initialize_barriers_valid _ _ _ _ _ _ Init) as [_ [_ Capable]].
  destruct (reachable_invariant c0 plan Valid Capable c Reach)
    as [progress Inv].
  destruct (thread_lookup c0 plan progress c i u Inv Found)
    as [th [Th [_ [_ [_ [[m Run] _]]]]]].
  rewrite State in Run.
  set (ph := progress_generation progress (block_of_thread th)) in Run.
  apply (PlanPrelude i th ph (firstn (progress_done progress i) (plan_steps plan i ph))
    (skipn (progress_done progress i) (plan_steps plan i ph)) env m Th); [symmetry; apply firstn_skipn|exact Run].
Qed.
End Prelude.
