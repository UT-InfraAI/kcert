(** * Plan.gp_ready_step at ph = 2 for the start predicate [gp_kstart''] (#1639 step 3b; STATUS "route (A)").
    PlanStep2's Section Step2 with [start := PlanStartX.gp_kstart''] and the phase-B part of [th_phase_env] restated
    to assume [gp_x_values plan (thread_block thread) envP] (which the phase-2 start provides) instead of holding for
    every prefix environment. Names: PlanStep2's with an [X] suffix. *)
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
  Plan PlanKernel PlanReady DenseTop PlanThread12 SourceBody PlanInv PlanSrc PlanStart PlanIterB2
  PlanStep2 PlanStartX PrefixX.
Import ListNotations.
Open Scope Z_scope.

Section Step2X.
Variables (settings:interleaving_settings) (threads:list barrier_thread) (memory:byte_memory).
Variables (plan:group_pipeline_plan) (T:Z) (params:list (nat*runtime_type)) (rows:Z).
Variables (galloc:nat -> nat) (goff:nat -> Z) (wgalloc:Z -> nat -> nat) (wgoff:nat -> Z) (grid:Z) (zalloc:nat) (zoff:Z).
Variables serial_mid serial_end:Z -> byte_memory.
Variables (LB:nat) (scfg:byte_memory_config) (sctx:thread_execution_context) (E0:runtime_environment).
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
Local Notation start := (gp_kstart'' plan T params rows scfg sctx E0).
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
Local Notation word thread := (gp_wordB plan galloc goff (thread_block thread)).
Local Notation Inv thread fz := (gp_phase_inv memory fz (serial_end (thread_block thread)) T (thread_lane thread) (word thread)).

Hypothesis width : iw = Index64.
Hypothesis T_range : 0 < T < 2^62.
Hypothesis D_pos : 0 < D.
Hypothesis cols_small : 0 <= KA /\ 0 <= KB /\ KA * D + 2 * T < 2^62 /\ KB * D + 2 * T < 2^62.
Hypothesis loop_ids : gk_lo2 N <> gk_hi2 N.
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
(** PlanThread12's th_phase_env, phase-B part. *)
Hypothesis th_phase_env : forall index thread envP, nth_error threads index = Some thread ->
  gp_prefix_env plan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP ->
  gp_x_values plan (thread_block thread) envP ->
  envA envP thread (gkf_lo2 F) = idx (KB * col thread) /\ envA envP thread (gkf_hi2 F) = idx (KB * col thread + KB) /\
  envA envP thread (gk_tid N) = idx (thread_lane thread) /\ envA envP thread (gk_cT N) = idx T /\
  envA envP thread (gk_active N) = Some (ScalarBinding (Bits (Integer W1) (flag_value (act thread)))) /\
  envA envP thread (gk_lo2 N) = None /\ envA envP thread (gk_hi2 N) = None /\
  envB (envA envP thread) thread (gkf_i2 F) = None.
(** PlanIterB2.gp_kiterB_inv's statement (discharged by it). *)
Hypothesis kiterB : forall index thread envP fz, nth_error threads index = Some thread ->
  gp_prefix_env plan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP ->
  environment_views gp_dense_view (envA envP thread) -> ready (block_of_thread thread) 2 fz ->
  memory_headers_equal memory fz -> gp_src_agree Index64 scfg sctx plan E0 (thread_block thread) envP ->
  let Inv := gp_phase_inv memory fz (serial_end (thread_block thread)) T (thread_lane thread) (word thread) in
  Inv 0%nat fz /\ forall j m, (j < nB thread)%nat -> Inv j m ->
    exists m' stp local,
      segment_run Index64 cfg (plan_context settings thread) YieldExit [] (gpp_bodyB plan)
        (gp_iter_env (EB envP thread) (gkf_i2 F) (KB * col thread + thread_lane thread) T j) m stp
        (RegionEnd YieldExit []) local m' /\
      ((forall e, In e (run_events stp) -> event_ok thread 2 e) /\ (length stp <= LB)%nat) /\ Inv (S j) m'.

(** A thread's phase B, run with the shared invariant. *)
Theorem gp_kphaseB_finalX : forall index thread control fz, nth_error threads index = Some thread ->
  start thread 2 control -> ready (block_of_thread thread) 2 fz -> memory_headers_equal memory fz ->
  exists steps final, phase_run Index64 cfg (plan_context settings thread) control fz steps ThreadFinished final /\
    (forall e, In e (run_events steps) -> event_ok thread 2 e) /\ Inv thread fz (nB thread) final /\
    (act thread = false -> run_events steps = []).
Proof.
  intros index thread control fz Found Start Ready Headers.
  destruct Start as [[E _]|[[E _]|[_ [envP [Env [Elo1 [Ehi1 [-> [Views [Agree Xv]]]]]]]]]]; [discriminate|discriminate|].
  assert (Rc : 0 <= col thread < D) by (unfold gp_col_of; apply Z.mod_pos_bound; exact D_pos).
  destruct (th_range index thread Found) as [Rl Rb].
  destruct cols_small as [KA0 [KB0 [SA SB]]].
  destruct (th_phase_env index thread envP Found Env Xv) as [Elo [Ehi [Etid [ET [Eact [Flo [Fhi Find]]]]]]].
  destruct (kiterB index thread envP fz Found Env (gp_control_env_views _ _ _ _ _ _ Views) Ready Headers Agree) as [I0 Iter].
  assert (KBc : KB * col thread + KB <= KB * D) by (clear - Rc KB0; nia).
  destruct (gp_phaseB_run plan cfg (plan_context settings thread) (th_context index thread Found) (thread_lane thread) T
    (act thread) Rl ltac:(lia) (envA envP thread) (KB * col thread) (KB * col thread + KB) Elo Ehi Etid ET Eact Flo Fhi
    loop_ids Find
    ltac:(clear - Rc KB0; nia) ltac:(clear - Rc KB0; nia) ltac:(clear - KBc SB Rl Rc KB0 T_range; lia) ltac:(clear - KBc SB T_range; lia)
    _ (fun j stp => (forall e, In e (run_events stp) -> event_ok thread 2 e) /\ (length stp <= LB)%nat) Iter fz I0)
    as [steps [s [stp [Run [_ [_ [Ev [Qs [Invs _]]]]]]]]].
  exists steps, (s (nB thread)); split; [exact Run|split; [|split; [exact (Invs _ (le_n _))|]]].
  - intros e I; rewrite Ev in I; destruct (gp_loop_events_in _ _ _ I) as [j [Lj Ij]]; exact (proj1 (Qs j Lj) e Ij).
  - intros Inactive; rewrite Ev, Inactive, gp_count_inactive by lia; reflexivity.
Qed.

(** A written cell is owned by the writing thread in phase 2. *)
Lemma gp_kphaseB_write_ownedX : forall thread control fz steps stop final A off,
  phase_run Index64 cfg (plan_context settings thread) control fz steps stop final ->
  (forall e, In e (run_events steps) -> event_ok thread 2 e) -> cell_writes A off (run_events steps) <> [] ->
  exists c, 4 * c <= off < 4 * c + 4 /\ owns (thread_block thread) (thread_lane thread) 2 A c.
Proof.
  intros thread control fz steps stop final A off Run Ok W.
  destruct (gp_cell_writes_cases A off (run_events steps)) as [Nil|[e [Ie We]]]; [contradiction|].
  pose proof We as We'; unfold writes_cell in We'; apply andb_true_iff in We' as [Wm _].
  pose proof (proj1 (access_writes_spec e) Wm) as Mode.
  destruct (Ok e Ie) as [[R _]|[c [Wd [Off [[_ Own]|[R _]]]]]]; [congruence| |congruence].
  destruct (gp_write_event_word Index64 cfg _ _ _ _ _ _ e A off Run Ie We Wd) as [_ [Ae Cov]].
  exists c; split; [lia|rewrite <- Ae; exact Own].
Qed.

Lemma gp_kblock_ofX : forall index thread, nth_error threads index = Some thread ->
  Z.of_N (block_of_thread thread) = thread_block thread.
Proof.
  intros index thread Found; rewrite (th_block index thread Found); destruct (th_range index thread Found) as [_ R].
  apply Z2N.id; lia.
Qed.

(** Plan.gp_ready_step at ph = 2. *)
Theorem gp_kready_step2X : forall block fz fz' (starts:nat -> thread_control),
  (exists index thread, nth_error threads index = Some thread /\ block_of_thread thread = block) ->
  ready block 2 fz -> memory_headers_equal memory fz -> memory_headers_equal fz fz' ->
  (forall index thread, nth_error threads index = Some thread -> block_of_thread thread = block -> start thread 2 (starts index)) ->
  (forall index thread steps stop final id offset, nth_error threads index = Some thread -> block_of_thread thread = block ->
    phase_run iw cfg (plan_context settings thread) (starts index) fz steps stop final -> at_stop stop = true ->
    cell_writes id offset (run_events steps) <> [] -> phase_cell fz' id offset = phase_cell final id offset) ->
  (forall id offset, (forall index thread steps stop final, nth_error threads index = Some thread -> block_of_thread thread = block ->
    phase_run iw cfg (plan_context settings thread) (starts index) fz steps stop final -> at_stop stop = true ->
    cell_writes id offset (run_events steps) = []) -> phase_cell fz' id offset = phase_cell fz id offset) ->
  ready block 3 fz'.
Proof.
  intros block fz fz' starts [i0 [t0 [F0 B0]]] Ready Headers Headers' Starts Written Unwritten.
  rewrite width in Written, Unwritten.
  unfold gp_kready in Ready |- *; cbv zeta in Ready |- *.
  set (b := Z.of_N block).
  assert (BlockIs : forall index thread, nth_error threads index = Some thread -> block_of_thread thread = block ->
    thread_block thread = b) by (intros index thread Found B; unfold b; rewrite <- B; symmetry; exact (gp_kblock_ofX index thread Found)).
  assert (ReadyT : forall index thread, nth_error threads index = Some thread -> block_of_thread thread = block ->
    ready (block_of_thread thread) 2 fz) by (intros index thread _ B; rewrite B; exact Ready).
  (* each thread's run, and every stopped run is it *)
  assert (Fin : forall index thread, nth_error threads index = Some thread -> block_of_thread thread = block ->
    exists steps final, phase_run Index64 cfg (plan_context settings thread) (starts index) fz steps ThreadFinished final /\
      (forall e, In e (run_events steps) -> event_ok thread 2 e) /\ Inv thread fz (nB thread) final /\
      (act thread = false -> run_events steps = []) /\
      forall steps' stop' final', phase_run Index64 cfg (plan_context settings thread) (starts index) fz steps' stop' final' ->
        at_stop stop' = true -> steps' = steps /\ final' = final).
  { intros index thread Found B.
    destruct (gp_kphaseB_finalX index thread (starts index) fz Found (Starts index thread Found B) (ReadyT index thread Found B) Headers)
      as [steps [final [Run [Ok [I Nil]]]]].
    exists steps, final; split; [exact Run|split; [exact Ok|split; [exact I|split; [exact Nil|]]]].
    intros steps' stop' final' Run' Stop'.
    rewrite <- width in Run, Run'.
    destruct (stopped_same settings _ _ _ _ _ _ _ _ _ Run' Stop' Run eq_refl) as [-> [_ ->]]; auto. }
  (* cells no thread of the block owns in phase 2 are not written *)
  assert (NoWrite : forall A off, (forall l c, 4 * c <= off < 4 * c + 4 -> ~ owns b l 2 A c) ->
    phase_cell fz' A off = phase_cell fz A off).
  { intros A off Never; apply Unwritten; intros index thread steps stop final Found B Run Stop.
    destruct (Fin index thread Found B) as [steps0 [final0 [Run0 [Ok0 [_ [_ Same]]]]]].
    destruct (Same _ _ _ Run Stop) as [-> _].
    destruct (cell_writes A off (run_events steps0)) eqn:C; [reflexivity|exfalso].
    destruct (gp_kphaseB_write_ownedX thread _ _ _ _ _ A off Run0 Ok0 ltac:(rewrite C; discriminate)) as [c [Rc Own]].
    rewrite (BlockIs index thread Found B) in Own; exact (Never _ _ Rc Own). }
  (* a cell no other lane writes holds the thread's final bytes *)
  assert (Owner : forall index thread A off, nth_error threads index = Some thread -> block_of_thread thread = block ->
    (forall l c, 4 * c <= off < 4 * c + 4 -> owns b l 2 A c -> l = thread_lane thread) ->
    forall steps final, phase_run Index64 cfg (plan_context settings thread) (starts index) fz steps ThreadFinished final ->
      phase_cell fz' A off = phase_cell final A off).
  { intros index thread A off Found B Lanes steps final Run.
    destruct (Fin index thread Found B) as [steps0 [final0 [Run0 [Ok0 [_ [_ Same]]]]]].
    destruct (Same _ _ _ Run eq_refl) as [-> ->].
    destruct (cell_writes A off (run_events steps0)) eqn:C.
    - rewrite (phase_run_memory _ _ _ _ _ _ _ _ Run0), apply_writes_untouched by exact C.
      apply Unwritten; intros index' thread' steps' stop' final' Found' B' Run' Stop'.
      destruct (Fin index' thread' Found' B') as [steps1 [final1 [Run1 [Ok1 [_ [_ Same1]]]]]].
      destruct (Same1 _ _ _ Run' Stop') as [-> _].
      destruct (cell_writes A off (run_events steps1)) eqn:C1; [reflexivity|exfalso].
      destruct (gp_kphaseB_write_ownedX thread' _ _ _ _ _ A off Run1 Ok1 ltac:(rewrite C1; discriminate)) as [c [Rc Own]].
      rewrite (BlockIs index' thread' Found' B') in Own.
      pose proof (Lanes _ _ Rc Own) as Ln.
      pose proof (pool_unique index index' thread thread' Found Found'
        ltac:(rewrite (BlockIs index thread Found B), (BlockIs index' thread' Found' B'); reflexivity) (eq_sym Ln)) as <-.
      rewrite Found in Found'; injection Found' as <-.
      destruct (Same1 _ _ _ Run0 eq_refl) as [E _]; rewrite E, C1 in C; discriminate.
    - apply (Written index thread steps0 ThreadFinished final0 A off Found B); [exact Run0|reflexivity|rewrite C; discriminate]. }
  (* a cell phase 2 never owns keeps fz *)
  assert (Other : forall A off p l' c', (p < 2)%nat -> owns b l' p A c' -> 4 * c' <= off < 4 * c' + 4 ->
    phase_cell fz' A off = phase_cell fz A off).
  { intros A off p l' c' Lp Own' R'; apply NoWrite; intros l c R Own.
    assert (c = c') as -> by lia.
    destruct (owns_unique _ _ _ _ _ _ _ _ Own Own') as [_ [_ E]]; lia. }
  pose proof Ready as [_ [Kept [Inact [Zc [Mid [Dup _]]]]]].
  pose proof (th_range i0 t0 F0) as [_ Rb0]; rewrite (BlockIs i0 t0 F0 B0) in Rb0.
  destruct T_range as [T0 T1].
  split; [exact (memory_headers_equal_trans' _ _ _ Headers Headers')|].
  split; [|split; [|split; [|split; [|split; [|]]]]].
  - intros A off NotOwned; rewrite NoWrite by (intros l c R; apply NotOwned; [lia|exact R]).
    apply Kept; intros l p c Lp; apply NotOwned; lia.
  - intros Inactive A off; rewrite <- (Inact Inactive A off).
    apply Unwritten; intros index thread steps stop final Found B Run Stop.
    destruct (Fin index thread Found B) as [steps1 [final1 [Run1 [Ok1 [I1 [Nil1 Same1]]]]]].
    destruct (Same1 _ _ _ Run Stop) as [-> _].
    rewrite Nil1; [reflexivity|rewrite (BlockIs index thread Found B); exact Inactive].
  - intros _ Active q i Rq Ri.
    rewrite (Other _ _ 0%nat (q mod T) (wgoff (ge_wview (gp_ez plan)) + q)); [apply Zc; auto|lia| |lia].
    split; [exact Rb0|split; [apply Z.mod_pos_bound; lia|left; split; [reflexivity|split; [reflexivity|]]]].
    exists q; split; [lia|split; reflexivity].
  - intros _ Active l A c i Own Ri NW.
    rewrite (Other _ _ 1%nat l c); [exact (Mid ltac:(lia) Active l A c i Own Ri NW)|lia|exact Own|lia].
  - intros _ Active e o i Ie Ro Ri.
    rewrite (Other _ _ 1%nat (o mod T) (wgoff (ge_wview e) + o)); [apply Dup; auto|lia| |lia].
    split; [exact Rb0|split; [apply Z.mod_pos_bound; lia|right; left; split; [reflexivity|]]].
    exists e; split; [exact Ie|split; [reflexivity|exists o; split; [lia|split; reflexivity]]].
  - intros _ Active l A c i Own Ri.
    pose proof Own as [_ [Rl O]].
    destruct O as [[P _]|[[P _]|[[P _]|[_ [v [a [o [Iv [Av [Sa [Ro [Lo Co]]]]]]]]]]]]; try discriminate.
    destruct (th_cover i0 t0 l F0 Rl) as [index [thread [Found [Bt Lt]]]].
    assert (B : block_of_thread thread = block) by (rewrite (th_block index thread Found), Bt, <- (th_block i0 t0 F0); exact B0).
    pose proof (BlockIs index thread Found B) as Bb.
    destruct (Fin index thread Found B) as [steps [final [Run [_ [I _]]]]].
    rewrite (Owner index thread A (4 * c + i) Found B) with (steps := steps) (final := final) by
      (exact Run || (intros l' c' R' Own'; assert (c' = c) as -> by lia;
                     destruct (owns_unique _ _ _ _ _ _ _ _ Own Own') as [_ [E _]]; congruence)).
    destruct I as [_ [_ Done]].
    rewrite <- Bb; apply (Done o A c A c i); [|rewrite Bb; exists v, a; repeat split; first [assumption|reflexivity|lia]|exact Ri].
    assert (Act : act thread = true) by (rewrite Bb; exact Active).
    rewrite Act, Lt.
    split; [|exact Lo].
    destruct (Z_le_gt_dec l KB) as [LK|LK].
    + pose proof (gp_count_cover (KB * col thread + l) (KB * col thread + KB) T T0 ltac:(lia)); lia.
    + exfalso; pose proof (Z.mod_le o T ltac:(lia) T0); lia.
Qed.
End Step2X.

(** ** Discharging [th_phase_env] (phase B) for one thread. The unbound-id hypotheses are PlanFreshEnv's:
    [Ul] from gp_env_unbound, [UA] = gp_envA_unbound's lo2/hi2 part, [UB] = gp_envB_unbound. *)
Lemma gp_ext_ne : forall env id v x, x <> id -> gp_extend env id v x = env x.
Proof. intros env id v x Ne; unfold gp_extend; apply Nat.eqb_neq in Ne; rewrite Ne; reflexivity. Qed.

Theorem gp_phase_envB_of : forall plan T params b l rows env0 envP,
  let F := gpp_F plan in let N := gpp_next plan in let KA := gpp_KA plan in let KB := gpp_KB plan in
  let c := gp_col_of plan b in let act := gp_active_of plan b rows in
  let EA := gp_envA plan envP l (KA * c) (KA * c + KA) act in
  gp_prefix_env plan T params b l rows env0 envP -> gp_x_values plan b envP ->
  envP (gk_lo1 N) = None /\ envP (gk_hi1 N) = None ->
  EA (gk_lo2 N) = None /\ EA (gk_hi2 N) = None ->
  gp_envB plan EA l (KB * c) (KB * c + KB) act (gkf_i2 F) = None ->
  EA (gkf_lo2 F) = Some (ScalarBinding (Bits Index (KB * c))) /\
  EA (gkf_hi2 F) = Some (ScalarBinding (Bits Index (KB * c + KB))) /\
  EA (gk_tid N) = Some (ScalarBinding (Bits Index l)) /\ EA (gk_cT N) = Some (ScalarBinding (Bits Index T)) /\
  EA (gk_active N) = Some (ScalarBinding (Bits (Integer W1) (flag_value act))) /\
  EA (gk_lo2 N) = None /\ EA (gk_hi2 N) = None /\
  gp_envB plan EA l (KB * c) (KB * c + KB) act (gkf_i2 F) = None.
Proof.
  intros plan T params b l rows env0 envP; cbv zeta; intros Env [_ [_ [Lo2 Hi2]]] [U1 U2] UA UB.
  destruct Env as [_ [_ [Etid [_ [ECT [_ [_ [Eact _]]]]]]]].
  assert (G : forall x v, envP x = Some v -> gp_envA plan envP l (gpp_KA plan * gp_col_of plan b)
      (gpp_KA plan * gp_col_of plan b + gpp_KA plan) (gp_active_of plan b rows) x = Some v).
  { intros x v E; unfold gp_envA; rewrite !gp_ext_ne; [exact E| |]; intros ->; congruence. }
  split; [exact (G _ _ Lo2)|split; [exact (G _ _ Hi2)|split; [exact (G _ _ Etid)|split; [exact (G _ _ ECT)|]]]].
  split; [exact (G _ _ Eact)|split; [exact (proj1 UA)|split; [exact (proj2 UA)|exact UB]]].
Qed.
