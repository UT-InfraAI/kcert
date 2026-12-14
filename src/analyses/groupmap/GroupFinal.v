(** * A finished group kernel against a serial group-by-group chain (#1639 part B, step 3b, stage side).
    A valid phase plan runs every block from the same initial memory; a serial source runs group [b] from the
    memory groups [0 .. b-1] left. [finished_serial_cell] compares the two cell by cell: if
    - the serial chain starts from the initial memory on the observed allocations,
    - serial group [b] leaves a cell unchanged when block [b] plans no write to it, and otherwise leaves the
      cell of block [b]'s last frozen memory ([PlanCells.finished_cell_frozen]),
    - only the first [G] blocks write observed cells,
    then the finished kernel memory and the serial memory after [G] groups agree on every observed cell.
    The per-group obligation (serial group [b] vs block [b]'s frozen memory) is the kernel-specific part. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory LaunchContext ThreadStep Interleaving Barrier AccessEvents Trace Ordering
  MemoryEquivalence AddressBinding PhaseAdmission Progress.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan PhaseInvariant PhaseCertificate.
From Kcert.Analyses.groupmap Require Import PlanCells.
Import ListNotations.

Lemma pool_events_in : forall select start pool index thread event,
  nth_error pool index=Some thread -> In event (select (start+index)%nat thread) -> In event (pool_events select start pool).
Proof.
  intros select start pool;revert start;induction pool as [|head pool IH];intros start index thread event Found Inside;
    [destruct index;discriminate|].
  cbn [pool_events];apply in_or_app;destruct index as [|index].
  - injection Found as <-;rewrite Nat.add_0_r in Inside;left;exact Inside.
  - right;apply (IH (S start) index thread event Found);rewrite Nat.add_succ_r in Inside;exact Inside.
Qed.

Lemma cell_writes_nil_member : forall id offset events event,
  cell_writes id offset events=[] -> In event events -> writes_cell event id offset=false.
Proof.
  intros id offset events event Empty Member;destruct (writes_cell event id offset) eqn:Writes;[|reflexivity].
  assert (Inside:In event (cell_writes id offset events)) by (unfold cell_writes;apply filter_In;auto).
  rewrite Empty in Inside;contradiction.
Qed.

Lemma cell_writes_nil_intro : forall id offset events,
  (forall event,In event events -> writes_cell event id offset=false) -> cell_writes id offset events=[].
Proof.
  intros id offset events None;induction events as [|event events IH];[reflexivity|].
  unfold cell_writes;cbn [filter];rewrite (None event (or_introl eq_refl));apply IH;intros other Member;apply None;right;exact Member.
Qed.

Section Final.
Variable initial:barrier_state.
Local Notation settings:=(collective_settings initial).
Local Notation capabilities:=(collective_capabilities initial).
Local Notation threads:=(collective_threads initial).
Local Notation memory:=(collective_memory initial).
Variable plan:phase_plan.
Hypothesis valid:phase_plan_valid settings threads memory plan.
Hypothesis capable:barrier_capabilities_check capabilities=true.

Local Notation phases thread:=(plan_phases plan (block_of_thread thread)).

(** Some thread of [block] plans a write to the cell. *)
Definition block_writes block id offset := exists index thread phase,
  nth_error threads index=Some thread /\ block_of_thread thread=block /\ (phase<=phases thread)%nat /\
  plan_writes plan index phase id offset.

(** The last frozen memory of block [b]. *)
Definition block_final (b:nat) := frozen threads memory plan (N.of_nat b) (S (plan_phases plan (N.of_nat b))).

Variable G:nat.
Variable serial:nat -> byte_memory.
Variable observed:nat -> Prop.
Hypothesis serial_start:forall id offset,observed id -> phase_cell (serial 0%nat) id offset=phase_cell memory id offset.
Hypothesis serial_unwritten:forall b id offset,(b<G)%nat -> observed id -> ~block_writes (N.of_nat b) id offset ->
  phase_cell (serial (S b)) id offset=phase_cell (serial b) id offset.
Hypothesis serial_written:forall b id offset,(b<G)%nat -> observed id -> block_writes (N.of_nat b) id offset ->
  phase_cell (serial (S b)) id offset=phase_cell (block_final b) id offset.
Hypothesis writers_active:forall block id offset,observed id -> block_writes block id offset -> (N.to_nat block<G)%nat.

Lemma serial_stable : forall id offset b0 n,observed id -> (b0<=n<=G)%nat ->
  (forall b,(b0<=b<n)%nat -> ~block_writes (N.of_nat b) id offset) ->
  phase_cell (serial n) id offset=phase_cell (serial b0) id offset.
Proof.
  intros id offset b0 n Observed;induction n as [|n IH];intros Range None.
  - replace b0 with 0%nat by lia;reflexivity.
  - destruct (Nat.eq_dec b0 (S n)) as [->|Other];[reflexivity|].
    rewrite serial_unwritten by (first [lia|exact Observed|apply None;lia]).
    apply IH;[lia|intros b Hb;apply None;lia].
Qed.

Lemma sequence_member : forall index thread phase event,
  nth_error threads index=Some thread -> (phase<=phases thread)%nat ->
  In event (run_events (plan_steps plan index phase)) -> In event (plan_sequence initial plan).
Proof.
  intros index thread phase event Found Bound Member;unfold plan_sequence.
  apply in_flat_map;exists phase;split;[apply in_seq;pose proof (plan_bound_above threads plan index thread Found);lia|].
  apply (pool_events_in _ 0 threads index thread event Found);cbn [Nat.add].
  destruct (Nat.leb_spec phase (phases thread));[exact Member|lia].
Qed.

Theorem finished_serial_cell : forall schedule final events id offset,
  run_trace schedule initial=Returned (final,events) -> collective_finished final -> observed id ->
  phase_cell (collective_memory final) id offset=phase_cell (serial G) id offset.
Proof.
  intros schedule final events id offset Run Finished Observed.
  destruct (cell_writes id offset (plan_sequence initial plan)) as [|event rest] eqn:Writes.
  - (* no planned write: both sides keep the initial cell *)
    assert (Final:phase_cell (collective_memory final) id offset=phase_cell memory id offset).
    { pose proof (finished_memory initial plan valid capable schedule final events Run Finished id) as Equiv.
      unfold phase_cell;destruct (collective_memory final id) as [a|] eqn:A;
        destruct (apply_writes memory (plan_sequence initial plan) id) as [b|] eqn:B;try contradiction.
      - destruct Equiv as [_ Cells];rewrite Cells.
        pose proof (apply_writes_same_cell_writes (plan_sequence initial plan) [] memory id offset) as Same.
        rewrite Writes in Same;specialize (Same eq_refl);unfold phase_cell in Same;rewrite B in Same;exact Same.
      - pose proof (apply_writes_same_cell_writes (plan_sequence initial plan) [] memory id offset) as Same.
        rewrite Writes in Same;specialize (Same eq_refl);unfold phase_cell in Same;rewrite B in Same;exact Same. }
    rewrite Final,(serial_stable id offset 0 G Observed ltac:(lia));[symmetry;apply serial_start;exact Observed|].
    intros b _ [index [thread [phase [Found [_ [Bound [written [Member Writes_event]]]]]]]].
    pose proof (sequence_member index thread phase written Found Bound Member) as Inside.
    rewrite (cell_writes_nil_member id offset _ written Writes Inside) in Writes_event;discriminate.
  - (* the writing block owns the cell *)
    assert (Inside:In event (cell_writes id offset (plan_sequence initial plan))) by (rewrite Writes;left;reflexivity).
    unfold cell_writes in Inside;apply filter_In in Inside as [Member Writes_event].
    unfold plan_sequence in Member;apply in_flat_map in Member as [phase [_ Member]].
    apply pool_events_member in Member as [index [thread [Found Member]]];cbn [Nat.add] in Member.
    destruct (Nat.leb_spec phase (phases thread)) as [Bound|];[|contradiction].
    set (block:=block_of_thread thread).
    assert (Owner:block_writes block id offset) by (exists index,thread,phase;repeat split;auto;exists event;auto).
    assert (Active:(N.to_nat block<G)%nat) by exact (writers_active block id offset Observed Owner).
    set (b:=N.to_nat block) in *.
    assert (Block_b:N.of_nat b=block) by (unfold b;apply N2Nat.id).
    rewrite (finished_cell_frozen initial plan valid capable schedule final events block id offset index thread Run Finished Found eq_refl).
    + rewrite (serial_stable id offset (S b) G Observed ltac:(lia)).
      * rewrite serial_written by (first [exact Active|exact Observed|rewrite Block_b;exact Owner]).
        unfold block_final;rewrite Block_b;reflexivity.
      * intros later Range [index' [thread' [phase' [Found' [Block' [Bound' Writes']]]]]].
        assert (Different:block_of_thread thread'<>block_of_thread thread).
        { rewrite Block';fold block;intros Same;rewrite <-Block_b in Same;apply Nat2N.inj in Same;lia. }
        destruct Writes' as [event' [Member' Writes_event']].
        pose proof (plan_writes_owner _ _ _ plan valid index thread phase id offset Found Bound
          (ex_intro _ event (conj Member Writes_event)) index' thread' phase' Found' Different Bound') as Empty.
        rewrite (cell_writes_nil_member id offset _ event' Empty Member') in Writes_event';discriminate.
    + intros index' thread' phase' Found' Different Bound'.
      apply cell_writes_nil_intro;intros event' Member'.
      destruct (writes_cell event' id offset) eqn:Writes';[|reflexivity].
      pose proof (plan_writes_owner _ _ _ plan valid index thread phase id offset Found Bound
        (ex_intro _ event (conj Member Writes_event)) index' thread' phase' Found' Different Bound') as Empty.
      rewrite (cell_writes_nil_member id offset _ event' Empty Member') in Writes';discriminate.
Qed.
End Final.
