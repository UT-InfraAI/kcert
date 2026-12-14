(** * Plan.gp_thread_phase at phases 1 and 2 (phase A, phase B) for the [loop.map_group_pipeline] kernel
    (#1639 step 3b, item (2)), from P3/P4 ([PhaseRun.gp_phaseA_run], [gp_phaseB_run]).
    The per-iteration obligation is isolated as [iterA]/[iterB]: from the phase's start (a prefix environment with
    dense views, the block's frozen memory), some invariant [Inv] holds at the start and every iteration [j < n]
    of the thread's strided loop runs the phase body to its end, its events within the footprints
    ([gp_event_ok] at the phase) and at most [LA]/[LB] steps long. The stage builds them from
    GroupRedirect.gr_region_forward + Events.region_segment + StoreEvents.gp_store_word / DenseTop.gp_event_word_top.
    Lengths: P3/P4 give [gp_steps_sum stp n + n + 3 (+4)], and [n <= KA] ([KB]). *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes FloatingBits StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AddressBinding LaunchContext ThreadStep AccessEvents Trace
  Interleaving Barrier PhaseAdmission FixedViews.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan PlanBuild PhaseViews SegmentRun ScalarSteps.
From Kcert.Analyses.coalesce Require Import CoalescedPoolInitialization.
From Kcert.Analyses.samefusion Require Import SameGroupKeepForm.
From Kcert.Analyses.groupmap Require Import GroupRedirect.
From Kcert.Forms.row_scan_stage Require Import StagedInitial StagedViews.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Candidate Total RunSpec PhaseRun
  Plan PlanKernel PlanReady DenseTop PlanThread0.
Import ListNotations.
Open Scope Z_scope.

(** ** Step counts *)
Lemma gp_sum_bound : forall (stp:nat -> list (option byte_access_event)) L (l:list nat),
  (forall j, In j l -> (length (stp j) <= L)%nat) ->
  (fold_right Nat.add 0 (map (fun j => length (stp j)) l) <= length l * L)%nat.
Proof.
  intros stp L l; induction l as [|j l IH]; intros B; cbn [fold_right map length]; [lia|].
  pose proof (B j (or_introl eq_refl)); pose proof (IH (fun k I => B k (or_intror I))); lia.
Qed.

Lemma gp_steps_sum_bound : forall stp n L, (forall j, (j < n)%nat -> (length (stp j) <= L)%nat) ->
  (gp_steps_sum stp n <= n * L)%nat.
Proof.
  intros stp n L B; unfold gp_steps_sum.
  rewrite <- (length_seq n 0) at 2; apply gp_sum_bound; intros j I; apply in_seq in I; apply B; lia.
Qed.

Lemma gp_count_bound : forall lo hi T K, 0 < T -> 0 <= K -> hi - lo <= K -> (gp_count lo hi T <= Z.to_nat K)%nat.
Proof.
  intros lo hi T K RT RK Le; unfold gp_count.
  assert (H : (hi - lo + T - 1) / T <= K).
  { destruct (Z_lt_le_dec (hi - lo) 1) as [Small|Big].
    - assert ((hi - lo + T - 1) / T < 1); [apply Z.div_lt_upper_bound; lia|lia].
    - apply Z.div_le_upper_bound; [lia|]; clear - RT Big Le.
      assert (0 <= (T - 1) * (hi - lo - 1)) by (apply Z.mul_nonneg_nonneg; lia).
      assert (T * (hi - lo) <= T * K) by (apply Z.mul_le_mono_nonneg_l; lia).
      lia. }
  lia.
Qed.

Lemma gp_loop_events_in : forall n stp e, In e (gp_loop_events n stp) -> exists j, (j < n)%nat /\ In e (run_events (stp j)).
Proof.
  intros n stp e I; unfold gp_loop_events in I; apply in_flat_map in I as [j [Ij Ie]].
  apply in_seq in Ij; exists j; split; [lia|exact Ie].
Qed.

Section Phases12.
Variables (settings:interleaving_settings) (threads:list barrier_thread) (memory:byte_memory) (fuel:nat).
Variables (plan:group_pipeline_plan) (T:Z) (params:list (nat*runtime_type)) (rows:Z).
Variables (galloc:nat -> nat) (goff:nat -> Z) (wgalloc:Z -> nat -> nat) (wgoff:nat -> Z) (grid:Z) (zalloc:nat) (zoff:Z).
Variables serial_mid serial_end:Z -> byte_memory.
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
Local Notation start := (gp_kstart plan T params rows).
Local Notation ready := (gp_kready plan T rows memory galloc goff wgalloc wgoff grid zalloc zoff serial_mid serial_end).
Local Notation event_ok := (gp_event_ok readonly owns).
Local Notation col thread := (gp_col_of plan (thread_block thread)).
Local Notation act thread := (gp_active_of plan (thread_block thread) rows).
Local Notation envA envP thread :=
  (gp_envA plan envP (thread_lane thread) (KA * col thread) (KA * col thread + KA) (act thread)).
Local Notation envB envA thread :=
  (gp_envB plan envA (thread_lane thread) (KB * col thread) (KB * col thread + KB) (act thread)).
Local Notation nA thread :=
  (gp_count (KA * col thread + thread_lane thread) (if act thread then KA * col thread + KA else KA * col thread) T).
Local Notation nB thread :=
  (gp_count (KB * col thread + thread_lane thread) (if act thread then KB * col thread + KB else KB * col thread) T).

Hypothesis width : iw = Index64.
Hypothesis T_range : 0 < T < 2^62.
Hypothesis D_pos : 0 < D.
Hypothesis cols_small : 0 <= KA /\ 0 <= KB /\ KA * D + 2 * T < 2^62 /\ KB * D + 2 * T < 2^62.
Hypothesis loop_ids : gk_lo1 N <> gk_hi1 N /\ gk_lo2 N <> gk_hi2 N.
Hypothesis th_context : forall index thread, nth_error threads index = Some thread ->
  check_execution_context Index64 (plan_context settings thread) = Returned tt.
Hypothesis th_range : forall index thread, nth_error threads index = Some thread ->
  0 <= thread_lane thread < T /\ 0 <= thread_block thread.
(** The phase environments: the source's column bounds, and the kernel's loop ids fresh. *)
Hypothesis th_phase_env : forall index thread envP, nth_error threads index = Some thread ->
  gp_prefix_env plan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP ->
  envP (gkf_lo1 F) = idx (KA * col thread) /\ envP (gkf_hi1 F) = idx (KA * col thread + KA) /\
  envP (gk_lo1 N) = None /\ envP (gk_hi1 N) = None /\ envA envP thread (gkf_i1 F) = None /\
  envA envP thread (gkf_lo2 F) = idx (KB * col thread) /\ envA envP thread (gkf_hi2 F) = idx (KB * col thread + KB) /\
  envA envP thread (gk_tid N) = idx (thread_lane thread) /\ envA envP thread (gk_cT N) = idx T /\
  envA envP thread (gk_active N) = Some (ScalarBinding (Bits (Integer W1) (flag_value (act thread)))) /\
  envA envP thread (gk_lo2 N) = None /\ envA envP thread (gk_hi2 N) = None /\
  envB (envA envP thread) thread (gkf_i2 F) = None.

(** The per-iteration runs (built by the stage). *)
Variables (LA LB:nat).
Hypothesis fuel1 : (Z.to_nat KA * (LA + 1) + 3 <= fuel)%nat.
Hypothesis fuel2 : (Z.to_nat KB * (LB + 1) + 4 <= fuel)%nat.
Hypothesis iterA : forall index thread envP fz, nth_error threads index = Some thread ->
  gp_prefix_env plan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP ->
  environment_views gp_dense_view envP -> ready (block_of_thread thread) 1 fz -> memory_headers_equal memory fz ->
  exists Inv:nat -> byte_memory -> Prop, Inv 0%nat fz /\ forall j m, (j < nA thread)%nat -> Inv j m ->
    exists m' stp local,
      segment_run Index64 cfg (plan_context settings thread) YieldExit [] (gpp_bodyA plan)
        (gp_iter_env (envA envP thread) (gkf_i1 F) (KA * col thread + thread_lane thread) T j) m stp
        (RegionEnd YieldExit []) local m' /\
      ((forall e, In e (run_events stp) -> event_ok thread 1 e) /\ (length stp <= LA)%nat) /\ Inv (S j) m'.
Hypothesis iterB : forall index thread envP fz, nth_error threads index = Some thread ->
  gp_prefix_env plan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP ->
  environment_views gp_dense_view (envA envP thread) -> ready (block_of_thread thread) 2 fz -> memory_headers_equal memory fz ->
  exists Inv:nat -> byte_memory -> Prop, Inv 0%nat fz /\ forall j m, (j < nB thread)%nat -> Inv j m ->
    exists m' stp local,
      segment_run Index64 cfg (plan_context settings thread) YieldExit [] (gpp_bodyB plan)
        (gp_iter_env (envB (envA envP thread) thread) (gkf_i2 F) (KB * col thread + thread_lane thread) T j) m stp
        (RegionEnd YieldExit []) local m' /\
      ((forall e, In e (run_events stp) -> event_ok thread 2 e) /\ (length stp <= LB)%nat) /\ Inv (S j) m'.

Lemma gp_col_range : forall index thread, nth_error threads index = Some thread -> 0 <= col thread < D.
Proof. intros index thread Found; unfold gp_col_of; apply Z.mod_pos_bound; exact D_pos. Qed.

(** Plan.gp_thread_phase at phase 1. *)
Theorem gp_kthread_phase1 : forall index thread control fz, nth_error threads index = Some thread ->
  start thread 1 control -> ready (block_of_thread thread) 1 fz -> memory_headers_equal memory fz ->
  exists steps stop final, phase_run iw cfg (plan_context settings thread) control fz steps stop final /\
    at_stop stop = true /\ (length steps <= fuel)%nat /\ (forall e, In e (run_events steps) -> event_ok thread 1 e) /\
    ((1 < 2)%nat -> exists next, gp_barrier_stop (gp_ksite plan) gp_kloops 1 stop next /\ start thread 2 next) /\
    (1%nat = 2%nat -> stop = ThreadFinished).
Proof.
  intros index thread control fz Found Start Ready Headers.
  destruct Start as [[E _]|[[_ [envP [Env [-> Views]]]]|[E _]]]; [discriminate| |discriminate].
  pose proof (gp_col_range index thread Found) as Rc.
  destruct (th_range index thread Found) as [Rl Rb].
  destruct cols_small as [KA0 [KB0 [SA SB]]].
  destruct (th_phase_env index thread envP Found Env) as [Elo [Ehi [Flo [Fhi [Find _]]]]].
  pose proof Env as [_ [_ [Etid [_ [ET [_ [_ [Eact _]]]]]]]].
  destruct (iterA index thread envP fz Found Env (gp_control_env_views _ _ _ _ _ _ Views) Ready Headers) as [Inv [I0 Iter]].
  assert (KAc : KA * col thread + KA <= KA * D) by (clear - Rc KA0; nia).
  destruct (gp_phaseA_run plan cfg (plan_context settings thread) (th_context index thread Found) (thread_lane thread) T
    (act thread) Rl ltac:(lia) envP (KA * col thread) (KA * col thread + KA) Elo Ehi Etid ET Eact Flo Fhi (proj1 loop_ids) Find
    ltac:(clear - Rc KA0; nia) ltac:(clear - Rc KA0; nia) ltac:(clear - KAc SA Rl Rc KA0 T_range; lia) ltac:(clear - KAc SA T_range; lia)
    Inv (fun j stp => (forall e, In e (run_events stp) -> event_ok thread 1 e) /\ (length stp <= LA)%nat) Iter fz I0)
    as [steps [s [stp [Run [_ [_ [Ev [Qs [_ Len]]]]]]]]].
  rewrite width.
  exists steps; eexists; eexists; split; [exact Run|split; [reflexivity|split; [|split]]].
  - assert (Nb : (nA thread <= Z.to_nat KA)%nat) by (apply gp_count_bound; destruct (act thread); lia).
    pose proof (gp_steps_sum_bound stp (nA thread) LA (fun j L => proj2 (Qs j L))).
    assert (nA thread * LA <= Z.to_nat KA * LA)%nat by (apply Nat.mul_le_mono_r; exact Nb).
    rewrite Len; clear - Nb H H0 fuel1; lia.
  - intros e I; rewrite Ev in I; destruct (gp_loop_events_in _ _ _ I) as [j [Lj Ij]]; exact (proj1 (Qs j Lj) e Ij).
  - split; [|intros E; discriminate].
    intros _; eexists; split.
    + rewrite gp_barrier2_region_split; exact (gp_kbarrier_stop plan 1 _ (gp_phaseB_region plan)).
    + right; right; split; [reflexivity|exists envP; split; [exact Env|split; [exact Elo|split; [exact Ehi|split; [reflexivity|]]]]].
      pose proof (phase_run_views gp_dense_view _ _ _ _ _ _ _ _ Run Views) as V2.
      rewrite gp_barrier2_region_split in V2; exact (gp_barrier_next_views _ _ _ _ _ _ _ V2).
Qed.

(** Plan.gp_thread_phase at phase 2. *)
Theorem gp_kthread_phase2 : forall index thread control fz, nth_error threads index = Some thread ->
  start thread 2 control -> ready (block_of_thread thread) 2 fz -> memory_headers_equal memory fz ->
  exists steps stop final, phase_run iw cfg (plan_context settings thread) control fz steps stop final /\
    at_stop stop = true /\ (length steps <= fuel)%nat /\ (forall e, In e (run_events steps) -> event_ok thread 2 e) /\
    ((2 < 2)%nat -> exists next, gp_barrier_stop (gp_ksite plan) gp_kloops 2 stop next /\ start thread 3 next) /\
    (2%nat = 2%nat -> stop = ThreadFinished).
Proof.
  intros index thread control fz Found Start Ready Headers.
  destruct Start as [[E _]|[[E _]|[_ [envP [Env [Elo1 [Ehi1 [-> Views]]]]]]]]; [discriminate|discriminate|].
  pose proof (gp_col_range index thread Found) as Rc.
  destruct (th_range index thread Found) as [Rl Rb].
  destruct cols_small as [KA0 [KB0 [SA SB]]].
  destruct (th_phase_env index thread envP Found Env) as [_ [_ [_ [_ [_ [Elo [Ehi [Etid [ET [Eact [Flo [Fhi Find]]]]]]]]]]]].
  destruct (iterB index thread envP fz Found Env (gp_control_env_views _ _ _ _ _ _ Views) Ready Headers) as [Inv [I0 Iter]].
  assert (KBc : KB * col thread + KB <= KB * D) by (clear - Rc KB0; nia).
  destruct (gp_phaseB_run plan cfg (plan_context settings thread) (th_context index thread Found) (thread_lane thread) T
    (act thread) Rl ltac:(lia) (envA envP thread) (KB * col thread) (KB * col thread + KB) Elo Ehi Etid ET Eact Flo Fhi
    (proj2 loop_ids) Find
    ltac:(clear - Rc KB0; nia) ltac:(clear - Rc KB0; nia) ltac:(clear - KBc SB Rl Rc KB0 T_range; lia) ltac:(clear - KBc SB T_range; lia)
    Inv (fun j stp => (forall e, In e (run_events stp) -> event_ok thread 2 e) /\ (length stp <= LB)%nat) Iter fz I0)
    as [steps [s [stp [Run [_ [_ [Ev [Qs [_ Len]]]]]]]]].
  rewrite width.
  exists steps; eexists; eexists; split; [exact Run|split; [reflexivity|split; [|split]]].
  - assert (Nb : (nB thread <= Z.to_nat KB)%nat) by (apply gp_count_bound; destruct (act thread); lia).
    pose proof (gp_steps_sum_bound stp (nB thread) LB (fun j L => proj2 (Qs j L))).
    assert (nB thread * LB <= Z.to_nat KB * LB)%nat by (apply Nat.mul_le_mono_r; exact Nb).
    rewrite Len; clear - Nb H H0 fuel2; lia.
  - intros e I; rewrite Ev in I; destruct (gp_loop_events_in _ _ _ I) as [j [Lj Ij]]; exact (proj1 (Qs j Lj) e Ij).
  - split; [intros L; lia|intros _; reflexivity].
Qed.
End Phases12.
