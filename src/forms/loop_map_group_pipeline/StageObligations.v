(** * The per-group cell obligations for the kernel's phase plan (#1639 part B, step 3b, stage item (3b)).
    [StageReduce.gp_chain_obligations] for [kplan := Plan.gp_plan], from
    - the kernel footprint: every planned write of thread (b, l) in phase [p] is a 4-byte word [c] it owns
      ([gp_kowns b l p A c]; [Plan.gp_plan_events]);
    - unique owners ([PlanKernel.gp_kowns_unique]) and caller ids that are never workgroup copies;
    - the frozen memory after phase B ([Plan.gp_plan_final]: [gp_kready] at phase 3; an active block's
      phase-2 cells hold the serial memory after the group, [serial_end]);
    - the source footprints: group [o]'s phase-A loop ([s o] to [mid o]) changes a caller cell only inside a word
      block [o] owns in phase 1, its phase-B loop ([mid o] to [s (S o)]) only inside a word owned in phase 2.
    The case analysis: a written cell is owned by exactly one (block, phase); phase-1 cells hold [mid b] after the
    kernel and are kept by phase B's loop; phase-2 cells hold [s (S b)]; an unwritten owned cell holds the initial
    byte in both runs (earlier groups own other cells); blocks of rows [>= rows] are idle. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory AccessEvents AddressBinding LaunchContext ThreadStep Interleaving Barrier
  PhaseAdmission Ordering.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan PhaseViews.
From Kcert.Analyses.samefusion Require Import SameGroupKeepForm.
From Kcert.Analyses.groupmap Require Import GroupRedirect PlanCells GroupFinal.
From Kcert.Forms.row_scan_stage Require Import StagedInitial.
From Kcert.Forms.loop_map_group_pipeline Require Import Form RunSpec PlanKernel PlanReady Plan StageReduce.
Import ListNotations.
Open Scope Z_scope.

Lemma word_of_offset : forall c c' off, 4 * c <= off < 4 * c + 4 -> 4 * c' <= off < 4 * c' + 4 -> c = c'.
Proof. intros c c' off H H'; lia. Qed.

Section Obligations.
Variable initial:barrier_state.
Local Notation settings:=(collective_settings initial).
Local Notation threads:=(collective_threads initial).
Local Notation memory:=(collective_memory initial).
Variables (fuel:nat) (site:nat -> N) (loops:nat -> list Z).
Local Notation kplan:=(gp_plan settings threads memory fuel site loops).

Variables (plan:group_pipeline_plan) (T rows:Z).
Variables (galloc:nat -> nat) (goff:nat -> Z) (wgalloc:Z -> nat -> nat) (wgoff:nat -> Z) (grid:Z) (zalloc:nat) (zoff:Z).
Variable readonly:nat -> Prop.
Local Notation owns:=(gp_kowns plan T galloc goff wgalloc wgoff grid).
Local Notation D:=(gpp_D plan).
Variables (s mid:nat -> byte_memory).
Local Notation serial_mid:=(fun b => mid (Z.to_nat b)).
Local Notation serial_end:=(fun b => s (S (Z.to_nat b))).
Variable observed:nat -> Prop.
Local Notation G:=(Z.to_nat rows * Z.to_nat D)%nat.

Hypothesis rows_nonneg:0 <= rows.
Hypothesis groups_positive:0 < D.
Hypothesis pool_ranges:forall index thread,nth_error threads index=Some thread ->
  0<=thread_block thread /\ block_of_thread thread=Z.to_N (thread_block thread).
Hypothesis pool_cover:forall b,(b < G)%nat -> exists index thread,nth_error threads index=Some thread /\ thread_block thread=Z.of_nat b.
Hypothesis events:forall index thread ph e,nth_error threads index=Some thread -> (ph<=2)%nat ->
  In e (run_events (plan_steps kplan index ph)) -> gp_event_ok readonly owns thread ph e.
(** [Plan.gp_plan_final] *)
Hypothesis ready3:forall index thread,nth_error threads index=Some thread ->
  gp_kready plan T rows memory galloc goff wgalloc wgoff grid zalloc zoff serial_mid serial_end (block_of_thread thread) 3
    (frozen threads memory kplan (block_of_thread thread) 3).
Hypothesis owns_unique:forall b l p b' l' p' A c,owns b l p A c -> owns b' l' p' A c -> b=b' /\ l=l' /\ p=p'.
Hypothesis observed_global:forall b w id,0 <= b < grid -> In w (gp_wviews plan) -> observed id -> id <> wgalloc b w.
Hypothesis start:forall id offset,observed id -> phase_cell (s 0%nat) id offset=phase_cell memory id offset.
Hypothesis frameA:forall o id off,(o < G)%nat -> observed id ->
  phase_cell (mid o) id off=phase_cell (s o) id off \/ exists l c,owns (Z.of_nat o) l 1 id c /\ 4 * c <= off < 4 * c + 4.
Hypothesis frameB:forall o id off,(o < G)%nat -> observed id ->
  phase_cell (s (S o)) id off=phase_cell (mid o) id off \/ exists l c,owns (Z.of_nat o) l 2 id c /\ 4 * c <= off < 4 * c + 4.

Hypothesis valid:phase_plan_valid settings threads memory kplan.

Lemma kplan_phases : forall block,plan_phases kplan block=2%nat.
Proof. reflexivity. Qed.

Lemma thread_block_of : forall index thread block,nth_error threads index=Some thread -> block_of_thread thread=block ->
  thread_block thread=Z.of_N block.
Proof.
  intros index thread block Found Block;destruct (pool_ranges index thread Found) as [Pos BlockEq].
  rewrite <-Block,BlockEq,Z2N.id by exact Pos;reflexivity.
Qed.

(** A planned write is a write to an owned word. *)
Lemma block_writes_owned : forall block id off,block_writes initial kplan block id off ->
  exists index thread p l c,nth_error threads index=Some thread /\ block_of_thread thread=block /\
    thread_block thread=Z.of_N block /\ (p<=2)%nat /\ owns (Z.of_N block) l p id c /\ 4 * c <= off < 4 * c + 4.
Proof.
  intros block id off [index [thread [p [Found [Block [Bound [e [Member Writes]]]]]]]].
  rewrite kplan_phases in Bound.
  pose proof (thread_block_of index thread block Found Block) as TB.
  unfold writes_cell in Writes;apply andb_true_iff in Writes as [W Cov].
  pose proof (proj1 (access_writes_spec e) W) as Mode.
  destruct (plan_run _ _ _ _ valid index thread p Found ltac:(rewrite kplan_phases;exact Bound)) as [final Run].
  pose proof (phase_run_events_valid _ _ _ _ _ _ _ _ _ Run Member) as Valid.
  destruct Valid as [a [_ [_ [_ [_ [_ [_ [_ [Len _]]]]]]]]].
  destruct (events index thread p e Found Bound Member) as [[R _]|[c [Width [Off K]]]];[congruence|].
  destruct K as [[_ Own]|[R _]];[|congruence].
  rewrite Width in Len;cbn in Len.
  unfold covers_cell in Cov;apply andb_true_iff in Cov as [Cov Hi];apply andb_true_iff in Cov as [Id Lo].
  apply Nat.eqb_eq in Id;apply Z.leb_le in Lo;apply Z.ltb_lt in Hi;rewrite Len in Hi;cbn in Hi;subst id.
  rewrite TB in Own;exists index,thread,p,(thread_lane thread),c.
  split;[exact Found|split;[exact Block|split;[exact TB|split;[exact Bound|split;[exact Own|lia]]]]].
Qed.
Lemma active_below : forall b,(b < G)%nat -> gp_active_of plan (Z.of_nat b) rows=true.
Proof.
  intros b Hb;unfold gp_active_of,gp_row_of;apply Z.ltb_lt;apply Z.div_lt_upper_bound;[exact groups_positive|].
  assert (Z.of_nat b < Z.of_nat G) by lia;rewrite Nat2Z.inj_mul,!Z2Nat.id in H by lia;lia.
Qed.

Lemma idle_above : forall b,(G <= b)%nat -> gp_active_of plan (Z.of_nat b) rows=false.
Proof.
  intros b Hb;unfold gp_active_of,gp_row_of;apply Z.ltb_ge;apply Z.div_le_lower_bound;[exact groups_positive|].
  assert (Z.of_nat G <= Z.of_nat b) by lia;rewrite Nat2Z.inj_mul,!Z2Nat.id in H by lia;lia.
Qed.

Lemma block_of_cover : forall index thread b,nth_error threads index=Some thread -> thread_block thread=Z.of_nat b ->
  block_of_thread thread=N.of_nat b.
Proof.
  intros index thread b Found TB;destruct (pool_ranges index thread Found) as [_ E];rewrite E,TB,<-nat_N_Z;apply N2Z.id.
Qed.

Lemma frozen_unwritten : forall block id off,~block_writes initial kplan block id off ->
  forall ph,(ph<=3)%nat -> phase_cell (frozen threads memory kplan block ph) id off=phase_cell memory id off.
Proof.
  intros block id off NW ph;induction ph as [|ph IH];intros Bound;[reflexivity|].
  erewrite frozen_step_unwritten;[apply IH;lia|].
  intros index thread Found Block;apply cell_writes_nil_intro;intros e Member.
  destruct (writes_cell e id off) eqn:Wr;[exfalso|reflexivity].
  apply NW;exists index,thread,ph;repeat split;[exact Found|exact Block|rewrite kplan_phases;lia|exists e;auto].
Qed.

Lemma owned_global : forall b l p id c,owns b l p id c -> observed id ->
  (p=1%nat \/ p=2%nat) /\ (forall w,In w (gp_wviews plan) -> id <> wgalloc b w).
Proof.
  intros b l p id c Own Obs;pose proof Own as [Hb [_ K]].
  assert (NW:forall w,In w (gp_wviews plan) -> id <> wgalloc b w) by (intros w I;exact (observed_global b w id Hb I Obs)).
  split;[|exact NW].
  destruct K as [[_ [E _]]|[[_ [e [Ie [E _]]]]|[[P _]|[P _]]]];auto;exfalso.
  - exact (NW _ (or_introl eq_refl) E).
  - exact (NW _ (or_intror (in_map _ _ _ Ie)) E).
Qed.

(** Earlier groups keep the cells a later group owns. *)
Lemma prior_kept : forall b l p id c off,(b < G)%nat -> observed id -> owns (Z.of_nat b) l p id c -> (p=1%nat \/ p=2%nat) ->
  4 * c <= off < 4 * c + 4 -> forall n,(n<=b)%nat -> phase_cell (s n) id off=phase_cell (s 0%nat) id off.
Proof.
  intros b l p id c off Hb Obs Own P R n;induction n as [|n IH];intros Hn;[reflexivity|].
  assert (Other:forall l' p' c',owns (Z.of_nat n) l' p' id c' -> 4 * c' <= off < 4 * c' + 4 -> False).
  { intros l' p' c' Own' R';pose proof (word_of_offset c c' off R R') as <-.
    destruct (owns_unique _ _ _ _ _ _ _ _ Own Own') as [E _];lia. }
  destruct (frameB n id off ltac:(lia) Obs) as [EB|[l2 [c2 [O2 R2]]]];[|exfalso;exact (Other _ _ _ O2 R2)].
  destruct (frameA n id off ltac:(lia) Obs) as [EA|[l1 [c1 [O1 R1]]]];[|exfalso;exact (Other _ _ _ O1 R1)].
  rewrite EB,EA;apply IH;lia.
Qed.

(** The frozen memory after phase B of an active block, on its owned global cells. *)
Lemma final_owned : forall index thread b l p id c off,nth_error threads index=Some thread -> block_of_thread thread=N.of_nat b ->
  (b < G)%nat -> observed id -> owns (Z.of_nat b) l p id c -> 4 * c <= off < 4 * c + 4 ->
  (p=1%nat /\ phase_cell (frozen threads memory kplan (N.of_nat b) 3) id off=phase_cell (mid b) id off) \/
  (p=2%nat /\ phase_cell (frozen threads memory kplan (N.of_nat b) 3) id off=phase_cell (s (S b)) id off).
Proof.
  intros index thread b l p id c off Found Block Hb Obs Own R.
  destruct (ready3 index thread Found) as [_ [_ [_ [_ [ClauseA [_ ClauseB]]]]]];rewrite Block in ClauseA,ClauseB.
  rewrite nat_N_Z in ClauseA,ClauseB;rewrite Nat2Z.id in ClauseA,ClauseB.
  pose proof (active_below b Hb) as Act.
  destruct (owned_global _ _ _ _ _ Own Obs) as [[->| ->] NW];[left|right];split;auto;
    replace off with (4 * c + (off - 4 * c)) by lia.
  - exact (ClauseA ltac:(lia) Act l id c (off - 4 * c) Own ltac:(lia) NW).
  - exact (ClauseB ltac:(lia) Act l id c (off - 4 * c) Own ltac:(lia)).
Qed.

Theorem gp_obligations : gp_chain_obligations initial kplan G s observed.
Proof.
  split;[|split].
  - (* serial_unwritten *)
    intros b id off Hb Obs NW.
    destruct (pool_cover b Hb) as [index [thread [Found TB]]].
    pose proof (block_of_cover index thread b Found TB) as Block.
    assert (Owned:forall l p c,owns (Z.of_nat b) l p id c -> 4 * c <= off < 4 * c + 4 ->
      phase_cell (s (S b)) id off=phase_cell (s b) id off).
    { intros l p c Own R.
      destruct (owned_global _ _ _ _ _ Own Obs) as [P _].
      rewrite (prior_kept b l p id c off Hb Obs Own P R b (le_n _)),start by exact Obs.
      rewrite <-(frozen_unwritten _ _ _ NW 3 ltac:(lia)).
      destruct (final_owned index thread b l p id c off Found Block Hb Obs Own R) as [[-> F]|[-> F]];rewrite F;[|reflexivity].
      destruct (frameB b id off Hb Obs) as [EB|[l2 [c2 [O2 R2]]]];[exact EB|].
      pose proof (word_of_offset c c2 off R R2) as <-;destruct (owns_unique _ _ _ _ _ _ _ _ Own O2) as [_ [_ E]];discriminate. }
    destruct (frameB b id off Hb Obs) as [EB|[l2 [c2 [O2 R2]]]];[|exact (Owned _ _ _ O2 R2)].
    destruct (frameA b id off Hb Obs) as [EA|[l1 [c1 [O1 R1]]]];[|exact (Owned _ _ _ O1 R1)].
    rewrite EB;exact EA.
  - (* serial_written *)
    intros b id off Hb Obs W.
    destruct (block_writes_owned _ _ _ W) as [index [thread [p [l [c [Found [Block [_ [_ [Own R]]]]]]]]]].
    rewrite nat_N_Z in Own.
    unfold block_final;rewrite kplan_phases.
    destruct (final_owned index thread b l p id c off Found Block Hb Obs Own R) as [[-> F]|[-> F]];rewrite F;[|reflexivity].
    destruct (frameB b id off Hb Obs) as [EB|[l2 [c2 [O2 R2]]]];[exact EB|].
    pose proof (word_of_offset c c2 off R R2) as <-;destruct (owns_unique _ _ _ _ _ _ _ _ Own O2) as [_ [_ E]];discriminate.
  - (* idle_final *)
    intros block id off Obs W Hge.
    destruct (block_writes_owned _ _ _ W) as [index [thread [p [l [c [Found [Block _]]]]]]].
    unfold block_final;rewrite kplan_phases,N2Nat.id.
    destruct (ready3 index thread Found) as [_ [_ [Idle _]]];rewrite Block in Idle.
    apply Idle;rewrite <-(N2Nat.id block),nat_N_Z;exact (idle_above _ Hge).
Qed.
End Obligations.
