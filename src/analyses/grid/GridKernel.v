(** * The device result of a persistent grid kernel is its canonical run's result

    Composition of the three grid pieces, for a kernel of the persistent shape ([persistent_body],
    [analyses/grid/GridStructure.v]) launched under the runtime contract ([grid_runtime_contract]):

    - [grid_structure_launch_ok] discharges the launch hypothesis of the premise P1;
    - P1 ([grid_barrier_conformance], [spec/target/GridBarrier.v]; instances a100_ and h100_grid_barrier_conformance) turns a finished device launch into a
      finished run of the grid machine with the same global memory;
    - [execute_grid_deterministic] ([analyses/grid/GridConfluence.v]) makes every finished run of the grid
      machine agree with any chosen one, under per-phase race freedom ([grid_frontier_race_free]).

    So the device's final global memory is the global memory of any finished run the proof chooses, for example
    the phase-ordered run that executes the phases as consecutive launches. Two obligations remain per kernel:
    race freedom of every reachable state, and the canonical run's memory against the source. The theorem
    compares global allocations only ([global_memory_equiv]); nothing about shared or private memory is used. *)

From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import GridBarrier.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence Barrier GridRelease.
From Kcert.Analyses Require Import grid.GridStructure grid.GridConfluence.

Lemma global_memory_equiv_byte_left : forall m n p,
  byte_memory_equiv m n -> global_memory_equiv n p -> global_memory_equiv m p.
Proof.
  intros m n p Hmn Hnp id. specialize (Hmn id). specialize (Hnp id).
  destruct (m id) as [a|], (n id) as [b|], (p id) as [c|]; try contradiction; auto.
  - intros Hdomain. assert (Hd : allocation_domain a = allocation_domain b)
      by (destruct Hmn as [Hh _]; unfold allocation_header in Hh; congruence).
    eapply allocation_equiv_trans; [exact Hmn|]. apply Hnp. rewrite <- Hd. exact Hdomain.
  - destruct Hmn as [Hh _]. unfold allocation_header in Hh. congruence.
Qed.

(** Under P1, the device's final global memory is that of every finished grid run of the kernel. *)
Theorem grid_device_canonical : forall device, grid_barrier_conformance device ->
  forall spec l init initial final, persistent_spec_check spec = true -> grid_launch_body l = persistent_body spec ->
  grid_runtime_contract l init -> grid_launch_initial l init = Returned initial -> grid_frontier_race_free initial ->
  device l init final ->
  forall schedule canonical,
  execute_grid (grid_launch_settings l) (grid_launch_capabilities l) (grid_launch_body l)
    (grid_launch_participants l) init schedule = Returned canonical ->
  global_memory_equiv (collective_memory (grid_collective canonical)) final.
Proof.
  intros device Hp spec l init initial final Hcheck Hbody Hcontract Hinit Hrace Hdevice schedule canonical Hcanonical.
  destruct (Hp l init final (grid_structure_launch_ok spec l init Hcheck Hbody Hcontract) Hdevice)
    as (schedule' & s & Hs & Hglobal).
  pose proof (execute_grid_deterministic _ _ _ _ _ initial Hinit Hrace schedule schedule' canonical s Hcanonical Hs) as Hdet.
  exact (global_memory_equiv_byte_left _ _ _ Hdet Hglobal).
Qed.
