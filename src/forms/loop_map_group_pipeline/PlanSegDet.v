(** * Barrier-free segments to a region terminator are deterministic (#1639 step 3b, phase B).
    Two runs of a thread from one state are prefixes of each other ([phase_run_prefix]); a run that has reached a
    region terminator with the [FinishThread] continuation can only step to [ThreadFinished], which never steps.
    So two segments of one region to terminators have the same steps, final memory and environment
    ([gp_segment_det]); the phase-B iteration uses it to read exact store cells off [StoreEvents.store_split_events]
    for the segment [Events.region_segment] builds. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding RuntimeTypes StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep AccessEvents.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun.
Import ListNotations.

Section Det.
Variables (iw:Scalar.index_width) (cfg:byte_memory_config) (ctx:thread_execution_context).

Lemma gp_phase_run_prefix : forall c m s1 t1 f1, phase_run iw cfg ctx c m s1 t1 f1 ->
  forall s2 t2 f2, phase_run iw cfg ctx c m s2 t2 f2 ->
  (exists r, s2 = s1 ++ r /\ phase_run iw cfg ctx t1 f1 r t2 f2) \/
  (exists r, s1 = s2 ++ r /\ phase_run iw cfg ctx t2 f2 r t1 f1).
Proof.
  induction 1 as [c m|c m n nm ob rest fin finm St Ac R IH]; intros s2 t2 f2 R2.
  - left; exists s2; split; [reflexivity|exact R2].
  - inversion R2 as [c' m'|c' m' n' nm' ob' rest' fin' finm' St' Ac' R']; subst.
    + right; exists (ob :: rest); split; [reflexivity|econstructor; eauto].
    + rewrite St in St'; injection St' as <- <-; rewrite Ac in Ac'; injection Ac' as <-.
      destruct (IH _ _ _ R') as [[r [-> Rr]]|[r [-> Rr]]]; [left|right]; exists r; split; auto.
Qed.

Lemma gp_finished_stuck : forall m r t f, phase_run iw cfg ctx ThreadFinished m r t f -> r = [] /\ t = ThreadFinished.
Proof.
  intros m r t f R; inversion R as [|c' m' n' nm' ob' rest' fin' finm' St' Ac' R']; subst; [auto|].
  unfold step_thread in St'; destruct (check_execution_context iw ctx); cbn [bind_execution] in St'; discriminate.
Qed.

Lemma gp_end_step : forall e ty k ids env m n m',
  step_thread iw cfg ctx (ThreadRunning e ty (RegionEnd k ids) env FinishThread) m = Returned (n, m') -> n = ThreadFinished.
Proof.
  intros e ty k ids env m n m' St; unfold step_thread in St.
  destruct (check_execution_context iw ctx); cbn [bind_execution] in St; try discriminate.
  destruct (exit_eqb k e); [|discriminate].
  destruct (lookup_bindings env ids) as [vs| | | |]; cbn [bind_execution] in St; try discriminate.
  destruct (runtime_arguments_check iw ty vs); [|discriminate].
  cbn [resume_continuation] in St; destruct vs; cbn [bind_execution] in St; [|discriminate].
  injection St as <- _; reflexivity.
Qed.

Theorem gp_segment_det : forall e ty R env m s1 k1 ids1 l1 f1 s2 k2 ids2 l2 f2,
  segment_run iw cfg ctx e ty R env m s1 (RegionEnd k1 ids1) l1 f1 ->
  segment_run iw cfg ctx e ty R env m s2 (RegionEnd k2 ids2) l2 f2 ->
  s1 = s2 /\ f1 = f2 /\ l1 = l2.
Proof.
  intros e ty R env m s1 k1 ids1 l1 f1 s2 k2 ids2 l2 f2 S1 S2.
  pose proof (S1 FinishThread) as R1; pose proof (S2 FinishThread) as R2.
  assert (Tail : forall ka idsa la fa kb idsb lb fb r,
    phase_run iw cfg ctx (ThreadRunning e ty (RegionEnd ka idsa) la FinishThread) fa r
      (ThreadRunning e ty (RegionEnd kb idsb) lb FinishThread) fb -> r = [] /\ la = lb /\ fa = fb).
  { intros ka idsa la fa kb idsb lb fb r Rr.
    inversion Rr as [|c' m' n' nm' ob' rest' fin' finm' St' Ac' R']; subst; [auto|].
    rewrite (gp_end_step _ _ _ _ _ _ _ _ St') in R'.
    destruct (gp_finished_stuck _ _ _ _ R') as [_ X]; discriminate. }
  destruct (gp_phase_run_prefix _ _ _ _ _ R1 _ _ _ R2) as [[r [-> Rr]]|[r [-> Rr]]].
  - destruct (Tail _ _ _ _ _ _ _ _ _ Rr) as [-> [-> ->]]; rewrite app_nil_r; auto.
  - destruct (Tail _ _ _ _ _ _ _ _ _ Rr) as [-> [-> ->]]; rewrite app_nil_r; auto.
Qed.
End Det.
