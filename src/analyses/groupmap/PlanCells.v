(** * Cells of a valid phase plan, block by block and phase by phase (#1639 part B, step 3b).
    [PhaseCertificate.finished_memory] gives a finished run's memory as the initial memory with every planned
    write applied in PHASE-major order over all blocks. For a kernel whose blocks own disjoint cells this is the
    same, cell by cell, as running each block alone ([finished_cell_frozen]: the cell of the finished memory is
    the cell of its owner block's last frozen memory). Within a block, one phase changes a cell only through the
    one thread that writes it ([frozen_step_cell]: the next frozen memory holds that thread's phase result there;
    [frozen_step_unwritten]: a cell no thread of the block writes keeps its value). So a kernel proof only
    compares, per block and phase, each thread's own barrier-free run with the serial schedule. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory LaunchContext ThreadStep Interleaving Barrier AccessEvents Trace Ordering
  MemoryEquivalence AddressBinding PhaseAdmission Progress.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan PhaseInvariant PhaseCertificate.
Import ListNotations.

Section Cells.
Variable settings:interleaving_settings.
Variable threads:list barrier_thread.
Variable memory:byte_memory.
Variable plan:phase_plan.
Hypothesis valid:phase_plan_valid settings threads memory plan.
Local Notation iw:=(launch_index_width (settings_limits settings)).
Local Notation cfg:=(settings_memory settings).
Local Notation phases thread:=(plan_phases plan (block_of_thread thread)).
Local Notation frozen_memory:=(frozen threads memory plan).

Definition plan_writes index phase id offset :=
  exists event,In event (run_events (plan_steps plan index phase)) /\ writes_cell event id offset=true.

Lemma apply_writes_nil_cells : forall events m id offset,
  cell_writes id offset events=[] -> phase_cell (apply_writes m events) id offset=phase_cell m id offset.
Proof.
  intros events m id offset Empty.
  rewrite (apply_writes_same_cell_writes events [] m id offset);[reflexivity|rewrite Empty;reflexivity].
Qed.

(** The writing thread's phase result fixes the cell in the next frozen memory. *)
Theorem frozen_step_cell : forall index thread phase id offset final_memory,
  nth_error threads index=Some thread -> (phase<=phases thread)%nat ->
  phase_run iw cfg (plan_context settings thread) (plan_start plan index phase)
    (frozen_memory (block_of_thread thread) phase) (plan_steps plan index phase) (plan_stop plan index phase) final_memory ->
  plan_writes index phase id offset ->
  phase_cell (frozen_memory (block_of_thread thread) (S phase)) id offset=phase_cell final_memory id offset.
Proof.
  intros index thread phase id offset final_memory Found Bound Run [event [Member Writes]].
  rewrite (phase_run_memory _ _ _ _ _ _ _ _ Run);cbn [frozen].
  apply apply_writes_same_cell_writes.
  unfold block_events;rewrite pool_events_cell_writes.
  assert (Covers:covers_cell event id offset=true) by (unfold writes_cell in Writes;apply andb_true_iff in Writes;exact (proj2 Writes)).
  destruct (covering_excludes settings threads memory plan valid index thread phase event id offset Found Bound Member Covers
    (or_intror I)) as [_ Peers].
  rewrite (pool_events_single _ 0 threads index thread Found);[cbn [Nat.add];rewrite N.eqb_refl;reflexivity|].
  intros other right Right Different;cbn [Nat.add].
  destruct (N.eqb_spec (block_of_thread right) (block_of_thread thread)) as [Same|Other];[|reflexivity].
  exact (Peers other right Right Different Same).
Qed.

(** A cell no thread of the block writes in the phase keeps its value. *)
Theorem frozen_step_unwritten : forall block phase id offset,
  (forall index thread,nth_error threads index=Some thread -> block_of_thread thread=block ->
    cell_writes id offset (run_events (plan_steps plan index phase))=[]) ->
  phase_cell (frozen_memory block (S phase)) id offset=phase_cell (frozen_memory block phase) id offset.
Proof.
  intros block phase id offset Empty;cbn [frozen];apply apply_writes_nil_cells.
  unfold block_events;rewrite pool_events_cell_writes;apply pool_events_nil;intros index thread Found;cbn [Nat.add].
  destruct (N.eqb_spec (block_of_thread thread) block) as [Same|_];[exact (Empty index thread Found Same)|reflexivity].
Qed.

(** Only the owner block writes a cell some thread of it writes. *)
Theorem plan_writes_owner : forall index thread phase id offset,
  nth_error threads index=Some thread -> (phase<=phases thread)%nat -> plan_writes index phase id offset ->
  forall other right other_phase,nth_error threads other=Some right -> block_of_thread right<>block_of_thread thread ->
    (other_phase<=phases right)%nat -> cell_writes id offset (run_events (plan_steps plan other other_phase))=[].
Proof.
  intros index thread phase id offset Found Bound [event [Member Writes]].
  assert (Covers:covers_cell event id offset=true) by (unfold writes_cell in Writes;apply andb_true_iff in Writes;exact (proj2 Writes)).
  exact (proj1 (covering_excludes settings threads memory plan valid index thread phase event id offset Found Bound Member
    Covers (or_intror I))).
Qed.
End Cells.

Section Finished.
Variable initial:barrier_state.
Local Notation settings:=(collective_settings initial).
Local Notation capabilities:=(collective_capabilities initial).
Local Notation threads:=(collective_threads initial).
Local Notation memory:=(collective_memory initial).
Variable plan:phase_plan.
Hypothesis valid:phase_plan_valid settings threads memory plan.
Hypothesis capable:barrier_capabilities_check capabilities=true.
Hypothesis fresh:collective_publications initial=[].
Local Notation phases thread:=(plan_phases plan (block_of_thread thread)).

(** A finished run's cell is its owner block's last frozen cell. *)
Theorem finished_cell_frozen : forall schedule final events block id offset index0 thread0,
  run_trace schedule initial=Returned (final,events) -> collective_finished final ->
  nth_error threads index0=Some thread0 -> block_of_thread thread0=block ->
  (forall index thread phase,nth_error threads index=Some thread -> block_of_thread thread<>block -> (phase<=phases thread)%nat ->
    cell_writes id offset (run_events (plan_steps plan index phase))=[]) ->
  phase_cell (collective_memory final) id offset=
  phase_cell (frozen threads memory plan block (S (plan_phases plan block))) id offset.
Proof.
  intros schedule final events block id offset index0 thread0 Run Finished Found0 Block0 Others.
  rewrite (finished_block_cell initial plan valid capable schedule final events block id offset Run Finished Others);
    [|intros index thread _ Same;rewrite Same;lia|right;exact I].
  rewrite frozen_writes;apply apply_writes_same_cell_writes.
  set (P:=plan_phases plan block).
  assert (Bound:(S P<=plan_bound threads plan)%nat)
    by (pose proof (plan_bound_above threads plan index0 thread0 Found0);subst P;rewrite <-Block0;lia).
  replace (plan_bound threads plan) with (S P+(plan_bound threads plan-S P))%nat by lia.
  rewrite seq_app,flat_map_app,cell_writes_app;cbn [Nat.add].
  rewrite (flat_map_cell_writes_nil id offset _ (seq (S P) (plan_bound threads plan-S P)));[rewrite app_nil_r|].
  - apply flat_map_cell_writes_ext;intros phase Member;apply in_seq in Member.
    unfold block_events;rewrite !pool_events_cell_writes;apply pool_events_ext;intros index thread Found;cbn [Nat.add].
    destruct (N.eqb_spec (block_of_thread thread) block) as [Same|_];[|reflexivity].
    rewrite Same;fold P;destruct (Nat.leb_spec phase P);[reflexivity|lia].
  - intros phase Member;apply in_seq in Member.
    rewrite pool_events_cell_writes;apply pool_events_nil;intros index thread Found;cbn [Nat.add].
    destruct (N.eqb_spec (block_of_thread thread) block) as [Same|_];[|reflexivity].
    rewrite Same;fold P;destruct (Nat.leb_spec phase P);[lia|reflexivity].
Qed.
End Finished.
