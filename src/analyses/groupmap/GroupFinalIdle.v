(** * [GroupFinal.finished_serial_cell] with idle blocks (#1639 part B, step 3b, stage side).
    The kernel launches [Rm * D] blocks; only the first [G = rows * D] run a source group. Instead of
    requiring that idle blocks plan no write to an observed cell ([writers_active]), [finished_serial_cell_idle]
    only needs that an idle block's last frozen memory keeps the initial cell ([idle_final]), the form
    [PlanReady.gp_kready] states for inactive blocks. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Interleaving Barrier Trace Progress PhaseAdmission.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan PhaseCertificate.
From Kcert.Analyses.groupmap Require Import PlanCells GroupFinal.
Import ListNotations.

Section Idle.
Variable initial:barrier_state.
Local Notation capabilities:=(collective_capabilities initial).
Local Notation threads:=(collective_threads initial).
Local Notation memory:=(collective_memory initial).
Variable plan:phase_plan.
Hypothesis valid:phase_plan_valid (collective_settings initial) threads memory plan.
Hypothesis capable:barrier_capabilities_check capabilities=true.
Local Notation phases thread:=(plan_phases plan (block_of_thread thread)).

Variable G:nat.
Variable serial:nat -> byte_memory.
Variable observed:nat -> Prop.
Hypothesis serial_start:forall id offset,observed id -> phase_cell (serial 0%nat) id offset=phase_cell memory id offset.
Hypothesis serial_unwritten:forall b id offset,(b<G)%nat -> observed id -> ~block_writes initial plan (N.of_nat b) id offset ->
  phase_cell (serial (S b)) id offset=phase_cell (serial b) id offset.
Hypothesis serial_written:forall b id offset,(b<G)%nat -> observed id -> block_writes initial plan (N.of_nat b) id offset ->
  phase_cell (serial (S b)) id offset=phase_cell (block_final initial plan b) id offset.
Hypothesis idle_final:forall block id offset,observed id -> block_writes initial plan block id offset -> (G<=N.to_nat block)%nat ->
  phase_cell (block_final initial plan (N.to_nat block)) id offset=phase_cell memory id offset.

Theorem finished_serial_cell_idle : forall schedule final events id offset,
  run_trace schedule initial=Returned (final,events) -> collective_finished final -> observed id ->
  phase_cell (collective_memory final) id offset=phase_cell (serial G) id offset.
Proof.
  intros schedule final events id offset Run Finished Observed.
  destruct (cell_writes id offset (plan_sequence initial plan)) as [|event rest] eqn:Writes.
  - assert (Final:phase_cell (collective_memory final) id offset=phase_cell memory id offset).
    { pose proof (finished_memory initial plan valid capable schedule final events Run Finished id) as Equiv.
      pose proof (apply_writes_same_cell_writes (plan_sequence initial plan) [] memory id offset) as Same.
      rewrite Writes in Same;specialize (Same eq_refl);unfold phase_cell in Same|-*.
      destruct (collective_memory final id) as [a|] eqn:A;
        destruct (apply_writes memory (plan_sequence initial plan) id) as [b|] eqn:B;try contradiction;cbn [apply_writes] in Same.
      - destruct Equiv as [_ Cells];rewrite Cells;exact Same.
      - exact Same. }
    rewrite Final,(serial_stable initial plan G serial observed serial_unwritten id offset 0 G Observed ltac:(lia));
      [symmetry;apply serial_start;exact Observed|].
    intros b _ [index [thread [phase [Found [_ [Bound [written [Member Writes_event]]]]]]]].
    pose proof (sequence_member initial plan index thread phase written Found Bound Member) as Inside.
    rewrite (cell_writes_nil_member id offset _ written Writes Inside) in Writes_event;discriminate.
  - assert (Inside:In event (cell_writes id offset (plan_sequence initial plan))) by (rewrite Writes;left;reflexivity).
    unfold cell_writes in Inside;apply filter_In in Inside as [Member Writes_event].
    unfold plan_sequence in Member;apply in_flat_map in Member as [phase [_ Member]].
    apply pool_events_member in Member as [index [thread [Found Member]]];cbn [Nat.add] in Member.
    destruct (Nat.leb_spec phase (phases thread)) as [Bound|];[|contradiction].
    set (block:=block_of_thread thread).
    assert (Owner:block_writes initial plan block id offset) by (exists index,thread,phase;repeat split;auto;exists event;auto).
    set (b:=N.to_nat block) in *.
    assert (Block_b:N.of_nat b=block) by (unfold b;apply N2Nat.id).
    assert (Others:forall later,later<>b -> ~block_writes initial plan (N.of_nat later) id offset).
    { intros later Diff [index' [thread' [phase' [Found' [Block' [Bound' Writes']]]]]].
      assert (Different:block_of_thread thread'<>block_of_thread thread).
      { rewrite Block';fold block;intros Same;rewrite <-Block_b in Same;apply Nat2N.inj in Same;lia. }
      destruct Writes' as [event' [Member' Writes_event']].
      pose proof (plan_writes_owner _ _ _ plan valid index thread phase id offset Found Bound
        (ex_intro _ event (conj Member Writes_event)) index' thread' phase' Found' Different Bound') as Empty.
      rewrite (cell_writes_nil_member id offset _ event' Empty Member') in Writes_event';discriminate. }
    rewrite (finished_cell_frozen initial plan valid capable schedule final events block id offset index thread Run Finished Found eq_refl).
    + destruct (Nat.lt_ge_cases b G) as [Active|Idle].
      * rewrite (serial_stable initial plan G serial observed serial_unwritten id offset (S b) G Observed ltac:(lia))
          by (intros later Range;apply Others;lia).
        rewrite serial_written by (first [exact Active|exact Observed|rewrite Block_b;exact Owner]).
        unfold block_final;rewrite Block_b;reflexivity.
      * pose proof (idle_final block id offset Observed Owner Idle) as Keep;unfold block_final in Keep;rewrite N2Nat.id in Keep.
        rewrite Keep,(serial_stable initial plan G serial observed serial_unwritten id offset 0 G Observed ltac:(lia))
          by (intros later Range;apply Others;lia).
        symmetry;apply serial_start;exact Observed.
    + intros index' thread' phase' Found' Different Bound'.
      apply cell_writes_nil_intro;intros event' Member'.
      destruct (writes_cell event' id offset) eqn:Writes';[|reflexivity].
      pose proof (plan_writes_owner _ _ _ plan valid index thread phase id offset Found Bound
        (ex_intro _ event (conj Member Writes_event)) index' thread' phase' Found' Different Bound') as Empty.
      rewrite (cell_writes_nil_member id offset _ event' Empty Member') in Writes';discriminate.
Qed.
End Idle.
