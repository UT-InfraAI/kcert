(** * Plan.gp_ready_step at ph = 1 for the [loop.map_group_pipeline] kernel (#1639 step 3b, item (2), phase A).
    Each thread of the block re-runs phase A ([PhaseRun.gp_phaseA_run]) with the shared invariant
    [PlanInv.gp_phase_inv memory fz (serial_mid b) T l (gp_wordA ..)] ([kiterA] = PlanIterA2.gp_kiterA_inv's
    statement), so its final memory satisfies the invariant at [nA]; [Plan.stopped_same] identifies every stopped
    run with that one. Then [gp_kready b 2 fz'] clause by clause:
    - a cell some thread writes is owned by that thread in phase 1, so cells owned in no phase and z's staged copy
      (phase 0) are not written ([owns_unique]) and keep [fz]'s bytes;
    - an inactive block's threads run no iteration ([nA = 0]), so their final memories are [fz];
    - a kept intermediate's word (or a workgroup duplicate's word) owned by lane [o mod T] is written by no other
      thread, and that lane's final memory holds [serial_mid b]'s bytes there (the invariant at [nA], [o] done).
    Mirrors PlanStep2. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes FloatingBits StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AddressBinding LaunchContext ThreadStep AccessEvents Trace
  Interleaving Barrier PhaseAdmission FixedViews Ordering.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan PlanBuild PhaseViews SegmentRun ScalarSteps WordCells.
From Kcert.Analyses.coalesce Require Import CoalescedPoolInitialization.
From Kcert.Analyses.samefusion Require Import SameGroupKeepForm.
From Kcert.Analyses.groupmap Require Import GroupRedirect.
From Kcert.Forms.row_scan_stage Require Import StagedInitial StagedViews.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Candidate Total RunSpec PhaseRun
  Plan PlanKernel PlanReady DenseTop PlanThread12 SourceBody PlanInv PlanSrc PlanStart PlanIterA2 PlanStep2.
Import ListNotations.
Open Scope Z_scope.

Section Step1.
Variables (settings:interleaving_settings) (threads:list barrier_thread) (memory:byte_memory).
Variables (plan:group_pipeline_plan) (T:Z) (params:list (nat*runtime_type)) (rows:Z).
Variables (galloc:nat -> nat) (goff:nat -> Z) (wgalloc:Z -> nat -> nat) (wgoff:nat -> Z) (grid:Z) (zalloc:nat) (zoff:Z).
Variables serial_mid serial_end:Z -> byte_memory.
Variables (LA:nat) (scfg:byte_memory_config) (sctx:thread_execution_context) (E0:runtime_environment).
Local Notation iw := (launch_index_width (settings_limits settings)).
Local Notation cfg := (settings_memory settings).
Local Notation F := (gpp_F plan).
Local Notation N := (gpp_next plan).
Local Notation D := (gpp_D plan).
Local Notation KA := (gpp_KA plan).
Local Notation KB := (gpp_KB plan).
Local Notation idx v := (Some (ScalarBinding (Bits Index v))).
Local Notation env0 thread := (coalesced_entry_environment thread).
Local Notation owns := (gp_kowns plan T galloc goff wgalloc wgoff grid).
Local Notation readonly := (gp_kreadonly plan galloc wgalloc grid).
Local Notation start := (gp_kstart' plan T params rows scfg sctx E0).
Local Notation ready := (gp_kready plan T rows memory galloc goff wgalloc wgoff grid zalloc zoff serial_mid serial_end).
Local Notation event_ok := (gp_event_ok readonly owns).
Local Notation col thread := (gp_col_of plan (thread_block thread)).
Local Notation act thread := (gp_active_of plan (thread_block thread) rows).
Local Notation envA envP thread :=
  (gp_envA plan envP (thread_lane thread) (KA * col thread) (KA * col thread + KA) (act thread)).
Local Notation envB envA thread :=
  (gp_envB plan envA (thread_lane thread) (KB * col thread) (KB * col thread + KB) (act thread)).
Local Notation EB envP thread := (envB (envA envP thread) thread).
Local Notation nB thread :=
  (gp_count (KB * col thread + thread_lane thread) (if act thread then KB * col thread + KB else KB * col thread) T).
Local Notation word thread := (gp_wordA plan galloc goff wgalloc wgoff (thread_block thread)).
Local Notation Inv thread fz := (gp_phase_inv memory fz (serial_mid (thread_block thread)) T (thread_lane thread) (word thread)).
Local Notation nA thread :=
  (gp_count (KA * col thread + thread_lane thread) (if act thread then KA * col thread + KA else KA * col thread) T).

Hypothesis width : iw = Index64.
Hypothesis T_range : 0 < T < 2^62.
Hypothesis D_pos : 0 < D.
Hypothesis cols_small : 0 <= KA /\ 0 <= KB /\ KA * D + 2 * T < 2^62 /\ KB * D + 2 * T < 2^62.
Hypothesis loop_ids : gk_lo1 N <> gk_hi1 N.
Hypothesis dup_sz : forall e, In e (gpp_dupsA plan) -> ge_sz e <= KA.
Hypothesis th_context : forall index thread, nth_error threads index = Some thread ->
  check_execution_context Index64 (plan_context settings thread) = Returned tt.
Hypothesis th_range : forall index thread, nth_error threads index = Some thread ->
  0 <= thread_lane thread < T /\ 0 <= thread_block thread < grid.
Hypothesis th_block : forall index thread, nth_error threads index = Some thread ->
  block_of_thread thread = Z.to_N (thread_block thread).
Hypothesis th_cover : forall index thread l, nth_error threads index = Some thread -> 0 <= l < T ->
  exists index' thread', nth_error threads index' = Some thread' /\ thread_block thread' = thread_block thread /\
    thread_lane thread' = l.
Hypothesis pool_unique : forall first second left right, nth_error threads first = Some left ->
  nth_error threads second = Some right -> thread_block left = thread_block right -> thread_lane left = thread_lane right ->
  first = second.
Hypothesis owns_unique : forall b l p b' l' p' A c, owns b l p A c -> owns b' l' p' A c -> b = b' /\ l = l' /\ p = p'.
(** PlanThread12's th_phase_env, phase-A part. *)
Hypothesis th_phase_env : forall index thread envP, nth_error threads index = Some thread ->
  gp_prefix_env plan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP ->
  envP (gkf_lo1 F) = idx (KA * col thread) /\ envP (gkf_hi1 F) = idx (KA * col thread + KA) /\
  envP (gk_lo1 N) = None /\ envP (gk_hi1 N) = None /\ envA envP thread (gkf_i1 F) = None.
(** PlanIterA2.gp_kiterA_inv's statement (discharged by it). *)
Hypothesis kiterA : forall index thread envP fz, nth_error threads index = Some thread ->
  gp_prefix_env plan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP ->
  environment_views gp_dense_view envP -> ready (block_of_thread thread) 1 fz ->
  memory_headers_equal memory fz -> gp_src_agree Index64 scfg sctx plan E0 (thread_block thread) envP ->
  let Inv := gp_phase_inv memory fz (serial_mid (thread_block thread)) T (thread_lane thread) (word thread) in
  Inv 0%nat fz /\ forall j m, (j < nA thread)%nat -> Inv j m ->
    exists m' stp local,
      segment_run Index64 cfg (plan_context settings thread) YieldExit [] (gpp_bodyA plan)
        (gp_iter_env (envA envP thread) (gkf_i1 F) (KA * col thread + thread_lane thread) T j) m stp
        (RegionEnd YieldExit []) local m' /\
      ((forall e, In e (run_events stp) -> event_ok thread 1 e) /\ (length stp <= LA)%nat) /\ Inv (S j) m'.

(** A thread's phase A, run with the shared invariant. *)
Theorem gp_kphaseA_final : forall index thread control fz, nth_error threads index = Some thread ->
  start thread 1 control -> ready (block_of_thread thread) 1 fz -> memory_headers_equal memory fz ->
  exists steps stop final, phase_run Index64 cfg (plan_context settings thread) control fz steps stop final /\
    at_stop stop = true /\
    (forall e, In e (run_events steps) -> event_ok thread 1 e) /\ Inv thread fz (nA thread) final /\
    (act thread = false -> run_events steps = []).
Proof.
  intros index thread control fz Found Start Ready Headers.
  destruct Start as [[E _]|[[_ [envP [Env [-> [Views Agree]]]]]|[E _]]]; [discriminate| |discriminate].
  assert (Rc : 0 <= col thread < D) by (unfold gp_col_of; apply Z.mod_pos_bound; exact D_pos).
  destruct (th_range index thread Found) as [Rl Rb].
  destruct cols_small as [KA0 [KB0 [SA SB]]].
  destruct (th_phase_env index thread envP Found Env) as [Elo [Ehi [Flo [Fhi Find]]]].
  pose proof Env as [_ [_ [Etid [_ [ET [_ [_ [Eact _]]]]]]]].
  destruct (kiterA index thread envP fz Found Env (gp_control_env_views _ _ _ _ _ _ Views) Ready Headers Agree) as [I0 Iter].
  assert (KAc : KA * col thread + KA <= KA * D) by (clear - Rc KA0; nia).
  destruct (gp_phaseA_run plan cfg (plan_context settings thread) (th_context index thread Found) (thread_lane thread) T
    (act thread) Rl ltac:(lia) envP (KA * col thread) (KA * col thread + KA) Elo Ehi Etid ET Eact Flo Fhi loop_ids Find
    ltac:(clear - Rc KA0; nia) ltac:(clear - Rc KA0; nia) ltac:(clear - KAc SA Rl Rc KA0 T_range; lia) ltac:(clear - KAc SA T_range; lia)
    _ (fun j stp => (forall e, In e (run_events stp) -> event_ok thread 1 e) /\ (length stp <= LA)%nat) Iter fz I0)
    as [steps [s [stp [Run [_ [_ [Ev [Qs [Invs _]]]]]]]]].
  exists steps; eexists; exists (s (nA thread)); split; [exact Run|split; [reflexivity|split; [|split; [exact (Invs _ (le_n _))|]]]].
  - intros e I; rewrite Ev in I; destruct (gp_loop_events_in _ _ _ I) as [j [Lj Ij]]; exact (proj1 (Qs j Lj) e Ij).
  - intros Inactive; rewrite Ev, Inactive, gp_count_inactive by lia; reflexivity.
Qed.

(** A written cell is owned by the writing thread in phase 1. *)
Lemma gp_kphaseA_write_owned : forall thread control fz steps stop final A off,
  phase_run Index64 cfg (plan_context settings thread) control fz steps stop final ->
  (forall e, In e (run_events steps) -> event_ok thread 1 e) -> cell_writes A off (run_events steps) <> [] ->
  exists c, 4 * c <= off < 4 * c + 4 /\ owns (thread_block thread) (thread_lane thread) 1 A c.
Proof.
  intros thread control fz steps stop final A off Run Ok W.
  destruct (gp_cell_writes_cases A off (run_events steps)) as [Nil|[e [Ie We]]]; [contradiction|].
  pose proof We as We'; unfold writes_cell in We'; apply andb_true_iff in We' as [Wm _].
  pose proof (proj1 (access_writes_spec e) Wm) as Mode.
  destruct (Ok e Ie) as [[R _]|[c [Wd [Off [[_ Own]|[R _]]]]]]; [congruence| |congruence].
  destruct (gp_write_event_word Index64 cfg _ _ _ _ _ _ e A off Run Ie We Wd) as [_ [Ae Cov]].
  exists c; split; [lia|rewrite <- Ae; exact Own].
Qed.

Lemma gp_kblock_of1 : forall index thread, nth_error threads index = Some thread ->
  Z.of_N (block_of_thread thread) = thread_block thread.
Proof.
  intros index thread Found; rewrite (th_block index thread Found); destruct (th_range index thread Found) as [_ R].
  apply Z2N.id; lia.
Qed.

(** Plan.gp_ready_step at ph = 1. *)
Theorem gp_kready_step1 : forall block fz fz' (starts:nat -> thread_control),
  (exists index thread, nth_error threads index = Some thread /\ block_of_thread thread = block) ->
  ready block 1 fz -> memory_headers_equal memory fz -> memory_headers_equal fz fz' ->
  (forall index thread, nth_error threads index = Some thread -> block_of_thread thread = block -> start thread 1 (starts index)) ->
  (forall index thread steps stop final id offset, nth_error threads index = Some thread -> block_of_thread thread = block ->
    phase_run iw cfg (plan_context settings thread) (starts index) fz steps stop final -> at_stop stop = true ->
    cell_writes id offset (run_events steps) <> [] -> phase_cell fz' id offset = phase_cell final id offset) ->
  (forall id offset, (forall index thread steps stop final, nth_error threads index = Some thread -> block_of_thread thread = block ->
    phase_run iw cfg (plan_context settings thread) (starts index) fz steps stop final -> at_stop stop = true ->
    cell_writes id offset (run_events steps) = []) -> phase_cell fz' id offset = phase_cell fz id offset) ->
  ready block 2 fz'.
Proof.
  intros block fz fz' starts [i0 [t0 [F0 B0]]] Ready Headers Headers' Starts Written Unwritten.
  rewrite width in Written, Unwritten.
  unfold gp_kready in Ready |- *; cbv zeta in Ready |- *.
  set (b := Z.of_N block).
  assert (BlockIs : forall index thread, nth_error threads index = Some thread -> block_of_thread thread = block ->
    thread_block thread = b) by (intros index thread Found B; unfold b; rewrite <- B; symmetry; exact (gp_kblock_of1 index thread Found)).
  assert (ReadyT : forall index thread, nth_error threads index = Some thread -> block_of_thread thread = block ->
    ready (block_of_thread thread) 1 fz) by (intros index thread _ B; rewrite B; exact Ready).
  assert (Fin : forall index thread, nth_error threads index = Some thread -> block_of_thread thread = block ->
    exists steps stop final, phase_run Index64 cfg (plan_context settings thread) (starts index) fz steps stop final /\
      at_stop stop = true /\
      (forall e, In e (run_events steps) -> event_ok thread 1 e) /\ Inv thread fz (nA thread) final /\
      (act thread = false -> run_events steps = []) /\
      forall steps' stop' final', phase_run Index64 cfg (plan_context settings thread) (starts index) fz steps' stop' final' ->
        at_stop stop' = true -> steps' = steps /\ stop' = stop /\ final' = final).
  { intros index thread Found B.
    destruct (gp_kphaseA_final index thread (starts index) fz Found (Starts index thread Found B) (ReadyT index thread Found B) Headers)
      as [steps [stop [final [Run [Stop [Ok [I Nil]]]]]]].
    exists steps, stop, final; split; [exact Run|split; [exact Stop|split; [exact Ok|split; [exact I|split; [exact Nil|]]]]].
    intros steps' stop' final' Run' Stop'.
    rewrite <- width in Run, Run'.
    destruct (stopped_same settings _ _ _ _ _ _ _ _ _ Run' Stop' Run Stop) as [-> [-> ->]]; auto. }
  assert (NoWrite : forall A off, (forall l c, 4 * c <= off < 4 * c + 4 -> ~ owns b l 1 A c) ->
    phase_cell fz' A off = phase_cell fz A off).
  { intros A off Never; apply Unwritten; intros index thread steps stop final Found B Run Stop.
    destruct (Fin index thread Found B) as [steps0 [stop0 [final0 [Run0 [_ [Ok0 [_ [_ Same]]]]]]]].
    destruct (Same _ _ _ Run Stop) as [-> _].
    destruct (cell_writes A off (run_events steps0)) eqn:C; [reflexivity|exfalso].
    destruct (gp_kphaseA_write_owned thread _ _ _ _ _ A off Run0 Ok0 ltac:(rewrite C; discriminate)) as [c [Rc Own]].
    rewrite (BlockIs index thread Found B) in Own; exact (Never _ _ Rc Own). }
  assert (Owner : forall index thread A off, nth_error threads index = Some thread -> block_of_thread thread = block ->
    (forall l c, 4 * c <= off < 4 * c + 4 -> owns b l 1 A c -> l = thread_lane thread) ->
    forall steps stop final, phase_run Index64 cfg (plan_context settings thread) (starts index) fz steps stop final ->
      at_stop stop = true -> phase_cell fz' A off = phase_cell final A off).
  { intros index thread A off Found B Lanes steps stop final Run Stop.
    destruct (Fin index thread Found B) as [steps0 [stop0 [final0 [Run0 [Stop0 [Ok0 [_ [_ Same]]]]]]]].
    destruct (Same _ _ _ Run Stop) as [-> [-> ->]].
    destruct (cell_writes A off (run_events steps0)) eqn:C.
    - rewrite (phase_run_memory _ _ _ _ _ _ _ _ Run0), apply_writes_untouched by exact C.
      apply Unwritten; intros index' thread' steps' stop' final' Found' B' Run' Stop'.
      destruct (Fin index' thread' Found' B') as [steps1 [stop1 [final1 [Run1 [Stop1 [Ok1 [_ [_ Same1]]]]]]]].
      destruct (Same1 _ _ _ Run' Stop') as [-> _].
      destruct (cell_writes A off (run_events steps1)) eqn:C1; [reflexivity|exfalso].
      destruct (gp_kphaseA_write_owned thread' _ _ _ _ _ A off Run1 Ok1 ltac:(rewrite C1; discriminate)) as [c [Rc Own]].
      rewrite (BlockIs index' thread' Found' B') in Own.
      pose proof (Lanes _ _ Rc Own) as Ln.
      pose proof (pool_unique index index' thread thread' Found Found'
        ltac:(rewrite (BlockIs index thread Found B), (BlockIs index' thread' Found' B'); reflexivity) (eq_sym Ln)) as <-.
      rewrite Found in Found'; injection Found' as <-.
      destruct (Same1 _ _ _ Run0 Stop0) as [E _]; rewrite E, C1 in C; discriminate.
    - apply (Written index thread steps0 stop0 final0 A off Found B); [exact Run0|exact Stop0|rewrite C; discriminate]. }
  assert (Other : forall A off p l' c', (p <> 1)%nat -> owns b l' p A c' -> 4 * c' <= off < 4 * c' + 4 ->
    phase_cell fz' A off = phase_cell fz A off).
  { intros A off p l' c' Lp Own' R'; apply NoWrite; intros l c R Own.
    assert (c = c') as -> by lia.
    destruct (owns_unique _ _ _ _ _ _ _ _ Own Own') as [_ [_ E]]; lia. }
  (* the owner lane of a phase-A word holds serial_mid's bytes *)
  assert (Lane : forall l A c i, 0 <= l < T -> owns b l 1 A c -> 0 <= i < 4 ->
    forall o sA sc, 0 <= o -> o mod T = l -> gp_wordA plan galloc goff wgalloc wgoff b o A c sA sc -> o < KA ->
    gp_active_of plan b rows = true ->
    phase_cell fz' A (4 * c + i) = phase_cell (serial_mid b) sA (4 * sc + i)).
  { intros l A c i Rl Own Ri o sA sc Ho Lo W OK Active.
    destruct (th_cover i0 t0 l F0 Rl) as [index [thread [Found [Bt Lt]]]].
    assert (B : block_of_thread thread = block) by (rewrite (th_block index thread Found), Bt, <- (th_block i0 t0 F0); exact B0).
    pose proof (BlockIs index thread Found B) as Bb.
    destruct (Fin index thread Found B) as [steps [stop [final [Run [Stop [_ [I _]]]]]]].
    rewrite (Owner index thread A (4 * c + i) Found B) with (steps := steps) (stop := stop) (final := final) by
      (exact Run || exact Stop || (intros l' c' R' Own'; assert (c' = c) as -> by lia;
                     destruct (owns_unique _ _ _ _ _ _ _ _ Own Own') as [_ [E _]]; congruence)).
    destruct I as [_ [_ Done]].
    rewrite <- Bb; apply (Done o A c sA sc i); [|rewrite Bb; exact W|exact Ri].
    assert (Act : act thread = true) by (rewrite Bb; exact Active).
    rewrite Act, Lt.
    split; [|exact Lo].
    destruct T_range as [T0 _].
    destruct (Z_le_gt_dec l KA) as [LK|LK].
    + pose proof (gp_count_cover (KA * col thread + l) (KA * col thread + KA) T T0 ltac:(lia)); lia.
    + exfalso; pose proof (Z.mod_le o T ltac:(lia) T0); lia. }
  pose proof Ready as [_ [Kept [Inact [Zc [Mid [Dup _]]]]]].
  pose proof (th_range i0 t0 F0) as [_ Rb0]; rewrite (BlockIs i0 t0 F0 B0) in Rb0.
  destruct T_range as [T0 T1].
  split; [exact (memory_headers_equal_trans' _ _ _ Headers Headers')|].
  split; [|split; [|split; [|split; [|split; [|]]]]].
  - intros A off NotOwned; rewrite NoWrite by (intros l c R; apply NotOwned; [lia|exact R]).
    apply Kept; intros l p c Lp; apply NotOwned; lia.
  - intros Inactive A off; rewrite <- (Inact Inactive A off).
    apply Unwritten; intros index thread steps stop final Found B Run Stop.
    destruct (Fin index thread Found B) as [steps1 [stop1 [final1 [Run1 [Stop1 [Ok1 [I1 [Nil1 Same1]]]]]]]].
    destruct (Same1 _ _ _ Run Stop) as [-> _].
    rewrite Nil1; [reflexivity|rewrite (BlockIs index thread Found B); exact Inactive].
  - intros _ Active q i Rq Ri.
    rewrite (Other _ _ 0%nat (q mod T) (wgoff (ge_wview (gp_ez plan)) + q)); [apply Zc; auto|lia| |lia].
    split; [exact Rb0|split; [apply Z.mod_pos_bound; lia|left; split; [reflexivity|split; [reflexivity|]]]].
    exists q; split; [lia|split; reflexivity].
  - intros _ Active l A c i Own Ri NW.
    pose proof Own as [_ [Rl O]].
    destruct O as [[P _]|[[_ [e [Ie [Ae _]]]]|[[_ [v [a [o [Iv [Av [Sa [Ro [Lo Co]]]]]]]]]|[P _]]]]; try discriminate.
    + exfalso; exact (NW _ (gp_wview_dup plan e Ie) Ae).
    + apply (Lane l A c i Rl Own Ri o A c ltac:(lia) Lo); [|lia|exact Active].
      right; exists v, a; repeat split; first [assumption|lia].
  - intros _ Active e o i Ie Ro Ri.
    assert (Own : owns b (o mod T) 1 (wgalloc b (ge_wview e)) (wgoff (ge_wview e) + o)).
    { split; [exact Rb0|split; [apply Z.mod_pos_bound; lia|right; left; split; [reflexivity|]]].
      exists e; split; [exact Ie|split; [reflexivity|exists o; split; [lia|split; reflexivity]]]. }
    apply (Lane (o mod T) _ _ i ltac:(apply Z.mod_pos_bound; lia) Own Ri o _ _ ltac:(lia) eq_refl);
      [|pose proof (dup_sz e Ie); lia|exact Active].
    left; exists e; repeat split; assumption.
  - intros L3; lia.
Qed.
End Step1.
