(** * Plan.v's hypotheses for the kernel, assembled (#1639 step 3b; STATUS "PlanHyps agent").
    [gp_plan_hyps_assembled]: StagePlan.gp_plan_hyps for the kernel instantiation with
    [start := PlanStart.gp_kstart' plan T params rows scfg sctx E0], [gp_kowns]/[gp_kreadonly], [gp_kready],
    [gp_ksite]/[gp_kloops], from
    - PlanStart0's Section Phase0 (phase 0: [gp_kstart_views'], [gp_kthread_phase0'], [gp_kready_step0']),
    - PlanThread12Src's Section Phases12Src (phases 1/2: [gp_kthread_phase1_src], [gp_kthread_phase2_src]),
    - PlanKernel's ownership hypotheses ([gp_kowns_unique], [gp_kreadonly_unowned]),
    - the pool facts of Plan.v's Section Plan, and
    - [ready_step1]/[ready_step2]: Plan.gp_ready_step at ph = 1 and ph = 2 (phase-A / phase-B agents). *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes FloatingBits StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AddressBinding LaunchContext ThreadStep AccessEvents Interleaving Barrier
  PhaseAdmission FixedViews.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan PlanBuild PhaseViews WordMemory WordCells ViewAccess SegmentRun ScalarSteps.
From Kcert.Spec.machine Require Import TypedStorage.
From Kcert.Analyses.coalesce Require Import CoalescedPoolInitialization.
From Kcert.Analyses.samefusion Require Import SameGroupKeepForm.
From Kcert.Analyses.groupmap Require Import GroupRedirect.
From Kcert.Forms.row_scan_stage Require Import StagedInitial StagedViews.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Candidate Total PassCheck CopyRun RunSpec PrefixRun
  Inject Plan PlanKernel PlanReady DenseTop PlanSrc PrefixAgree PlanStart PlanThread0 PlanStart0 PlanThread12 PlanThread12Src
  PlanRuns StagePlan.
Import ListNotations.
Open Scope Z_scope.

Section Assemble.
Variables (settings:interleaving_settings) (threads:list barrier_thread) (memory:byte_memory) (fuel:nat).
Variables (plan:group_pipeline_plan) (T:Z) (params:list (nat*runtime_type)) (rows Rm:Z).
Variables (galloc:nat -> nat) (goff:nat -> Z) (wgalloc:Z -> nat -> nat) (wgoff:nat -> Z) (grid:Z) (zalloc:nat) (zoff:Z).
Variables serial_mid serial_end:Z -> byte_memory.
(** The source's memory configuration, context and argument environment (gp_chain's). *)
Variables (scfg:byte_memory_config) (sctx:thread_execution_context) (E0:runtime_environment).
Local Notation iw := (launch_index_width (settings_limits settings)).
Local Notation cfg := (settings_memory settings).
Local Notation F := (gpp_F plan).
Local Notation N := (gpp_next plan).
Local Notation D := (gpp_D plan).
Local Notation env0 thread := (coalesced_entry_environment thread).
Local Notation launch thread := (thread_context (collective_thread thread)).
Local Notation own thread := (execution_access_context (plan_context settings thread)).
Local Notation owns := (gp_kowns plan T galloc goff wgalloc wgoff grid).
Local Notation readonly := (gp_kreadonly plan galloc wgalloc grid).
Local Notation start := (gp_kstart' plan T params rows scfg sctx E0).
Local Notation ready := (gp_kready plan T rows memory galloc goff wgalloc wgoff grid zalloc zoff serial_mid serial_end).
Local Notation event_ok := (gp_event_ok readonly owns).

Variables (ez:gr_entry) (erest:list gr_entry).
Hypothesis ez_head : gpp_entriesB plan = ez :: erest.
Hypothesis width : iw = Index64.
Hypothesis T_range : 0 < T < 2^62.
Hypothesis D_pos : 0 < D.
Hypothesis grid_range : Rm * D < 2^62.
Hypothesis rows_range : 0 <= rows < 2^64.
Hypothesis total : gp_totalsb Index64 params plan = true.
Hypothesis entries_range : Forall (fun e => 0 <= ge_cr e /\ 0 <= ge_cd e /\ 0 < ge_sz e /\
  ge_cr e * Rm + ge_cd e * D + ge_sz e <= 2^63) (gpp_entriesB plan).
Hypothesis distinct : NoDup (gp_prefix_ids plan Index64).
Hypothesis copy_distinct : gk_e N <> gk_g N /\ gk_e N <> gk_v N /\ gk_g N <> gk_v N /\
  gpp_z plan <> gk_g N /\ gpp_z plan <> gk_v N /\ gpp_z plan <> gk_e N /\
  ge_wview ez <> gk_g N /\ ge_wview ez <> gk_v N /\ ge_wview ez <> gk_e N /\
  ge_base ez <> gk_e N /\ ge_base ez <> gk_g N /\ ge_base ez <> gk_v N.
Hypothesis sz_small : ge_sz ez + T < 2^62.
Hypothesis wgoff_ez : wgoff (ge_wview ez) = 0.
Hypothesis z_readonly : readonly zalloc.
Hypothesis expected_views : phase_fixed_views_region (gp_expected plan T Index64) = true.   (* PassCheck gpf_fixed *)

(** Per pool thread (b := thread_block, l := thread_lane, env0 := its entry environment). *)
Hypothesis th_state : forall index thread, nth_error threads index = Some thread ->
  thread_state (collective_thread thread) = initial_thread_control (gp_expected plan T Index64) (env0 thread).
Hypothesis th_views : forall index thread, nth_error threads index = Some thread ->
  environment_views gp_dense_view (env0 thread).                 (* DenseTop.gp_dense_env_views + Dense.gp_entry_dense *)
Hypothesis th_context : forall index thread, nth_error threads index = Some thread ->
  check_execution_context Index64 (plan_context settings thread) = Returned tt /\
  gpu_identity_value (launch thread) GpuThreadId AxisX = thread_lane thread /\
  gpu_identity_value (launch thread) GpuBlockId AxisX = thread_block thread.
Hypothesis th_range : forall index thread, nth_error threads index = Some thread ->
  0 <= thread_lane thread < T /\ 0 <= thread_block thread < Rm * D.
Hypothesis th_grid : forall index thread, nth_error threads index = Some thread -> thread_block thread < grid.
Hypothesis th_env : forall index thread, nth_error threads index = Some thread ->
  gp_holds Index64 (env0 thread) (map gp_param_static params) /\
  env0 thread (gkf_upper F) = Some (ScalarBinding (Bits Index rows)) /\
  (forall id, In id (gp_prefix_ids plan Index64) -> env0 thread id = None) /\
  (forall x, In x [gk_e N; gk_g N; gk_v N] -> env0 thread x = None /\ ~ In x (gp_prefix_ids plan Index64)).
Hypothesis th_z : forall index thread, nth_error threads index = Some thread ->
  exists dz Ez zdom zbase, env0 thread (gpp_z plan) = Some (FloatingMemrefBinding Binary32 dz) /\
    view_allocation dz = zalloc /\ view_at Index64 cfg (own thread) ReadAccess memory dz Ez zdom zbase /\
    gp_base_of plan (thread_block thread) ez + ge_sz ez <= Ez /\ Ez + T < 2^62 /\
    (forall i, gp_base_of plan (thread_block thread) ez <= i < gp_base_of plan (thread_block thread) ez + ge_sz ez ->
       exists bytes, word_at memory zalloc i bytes).
Hypothesis th_w : forall index thread, nth_error threads index = Some thread ->
  exists dW wdom wbase, env0 thread (ge_wview ez) = Some (FloatingMemrefBinding Binary32 dW) /\
    view_allocation dW = wgalloc (thread_block thread) (ge_wview ez) /\
    view_at Index64 cfg (own thread) WriteAccess memory dW (ge_sz ez) wdom wbase.
(** Every pool thread's entry environment binds the source arguments as [E0] does (PrefixAgree.gp_src_env_entry). *)
Hypothesis th_src : forall index thread, nth_error threads index = Some thread -> gp_src_env E0 (env0 thread).

Hypothesis fuel0 : (gp_phase0_len plan T <= fuel)%nat.

Hypothesis th_block : forall index thread, nth_error threads index = Some thread ->
  block_of_thread thread = Z.to_N (thread_block thread).
Hypothesis th_cover : forall index thread l, nth_error threads index = Some thread -> 0 <= l < T ->
  exists index' thread', nth_error threads index' = Some thread' /\ thread_block thread' = thread_block thread /\
    thread_lane thread' = l.
Hypothesis zoff_zero : zoff = 0.
Local Notation KA := (gpp_KA plan).
Local Notation KB := (gpp_KB plan).
Local Notation idx v := (Some (ScalarBinding (Bits Index v))).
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

(** Phases 1/2 (PlanThread12Src). *)
Hypothesis cols_small : 0 <= KA /\ 0 <= KB /\ KA * D + 2 * T < 2^62 /\ KB * D + 2 * T < 2^62.
Hypothesis loop_ids : gk_lo1 N <> gk_hi1 N /\ gk_lo2 N <> gk_hi2 N.
Hypothesis th_phase_env : forall index thread envP, nth_error threads index = Some thread ->
  gp_prefix_env plan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP ->
  gp_src_agree Index64 scfg sctx plan E0 (thread_block thread) envP ->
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
  gp_src_agree Index64 scfg sctx plan E0 (thread_block thread) envP ->
  exists Inv:nat -> byte_memory -> Prop, Inv 0%nat fz /\ forall j m, (j < nA thread)%nat -> Inv j m ->
    exists m' stp local,
      segment_run Index64 cfg (plan_context settings thread) YieldExit [] (gpp_bodyA plan)
        (gp_iter_env (envA envP thread) (gkf_i1 F) (KA * col thread + thread_lane thread) T j) m stp
        (RegionEnd YieldExit []) local m' /\
      ((forall e, In e (run_events stp) -> event_ok thread 1 e) /\ (length stp <= LA)%nat) /\ Inv (S j) m'.
Hypothesis iterB : forall index thread envP fz, nth_error threads index = Some thread ->
  gp_prefix_env plan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP ->
  environment_views gp_dense_view (envA envP thread) -> ready (block_of_thread thread) 2 fz -> memory_headers_equal memory fz ->
  gp_src_agree Index64 scfg sctx plan E0 (thread_block thread) envP ->
  exists Inv:nat -> byte_memory -> Prop, Inv 0%nat fz /\ forall j m, (j < nB thread)%nat -> Inv j m ->
    exists m' stp local,
      segment_run Index64 cfg (plan_context settings thread) YieldExit [] (gpp_bodyB plan)
        (gp_iter_env (envB (envA envP thread) thread) (gkf_i2 F) (KB * col thread + thread_lane thread) T j) m stp
        (RegionEnd YieldExit []) local m' /\
      ((forall e, In e (run_events stp) -> event_ok thread 2 e) /\ (length stp <= LB)%nat) /\ Inv (S j) m'.


(** Pool facts of Plan.v's Section Plan. *)
Hypothesis pool_unique : forall first second left right, nth_error threads first = Some left ->
  nth_error threads second = Some right -> thread_block left = thread_block right -> thread_lane left = thread_lane right ->
  first = second.
Hypothesis pool_bound_contexts : forall thread, In thread threads ->
  check_bound_launch_context (settings_limits settings) (settings_shape settings) (thread_context (collective_thread thread)) =
    Returned tt.
Hypothesis pool_fresh : forall index thread, nth_error threads index = Some thread ->
  collective_wait thread = None /\ collective_generation thread = 0%N.
Hypothesis disjoint : allocations_disjoint memory.

(** Ownership (PlanKernel's Section Kernel). *)
Hypothesis injective : gp_injectiveb plan = true.
Hypothesis wviews_nodup : NoDup (gp_wviews plan).
Hypothesis ts_not_outs : forall v, In v (gpp_ts plan) -> ~ In v (gpp_outs plan).
Hypothesis galloc_injective : forall v v', In v (gp_written plan) -> In v' (gp_written plan) -> galloc v = galloc v' -> v = v'.
Hypothesis wgalloc_injective : forall b b' w w', 0 <= b < grid -> 0 <= b' < grid -> In w (gp_wviews plan) ->
  In w' (gp_wviews plan) -> wgalloc b w = wgalloc b' w' -> b = b' /\ w = w'.
Hypothesis wgalloc_global : forall b w v, 0 <= b < grid -> In w (gp_wviews plan) -> In v (gp_written plan) ->
  wgalloc b w <> galloc v.

(** Plan.gp_ready_step at ph = 1 and ph = 2 (phase-A / phase-B agents: PlanStep1.v / PlanStep2.v). *)
Local Notation ready_step ph := (forall block fz fz' (starts:nat -> thread_control),
  (exists index thread, nth_error threads index = Some thread /\ block_of_thread thread = block) ->
  ready block ph fz -> memory_headers_equal memory fz -> memory_headers_equal fz fz' ->
  (forall index thread, nth_error threads index = Some thread -> block_of_thread thread = block -> start thread ph (starts index)) ->
  (forall index thread steps stop final id offset, nth_error threads index = Some thread -> block_of_thread thread = block ->
    phase_run iw cfg (plan_context settings thread) (starts index) fz steps stop final -> at_stop stop = true ->
    cell_writes id offset (run_events steps) <> [] -> phase_cell fz' id offset = phase_cell final id offset) ->
  (forall id offset, (forall index thread steps stop final, nth_error threads index = Some thread ->
    block_of_thread thread = block ->
    phase_run iw cfg (plan_context settings thread) (starts index) fz steps stop final -> at_stop stop = true ->
    cell_writes id offset (run_events steps) = []) -> phase_cell fz' id offset = phase_cell fz id offset) ->
  ready block (S ph) fz').
Hypothesis ready_step1 : ready_step 1%nat.
Hypothesis ready_step2 : ready_step 2%nat.

Theorem gp_plan_hyps_assembled :
  gp_plan_hyps settings threads memory fuel readonly owns start ready (gp_ksite plan) gp_kloops.
Proof.
  assert (T0 : 0 < T) by lia.
  unfold gp_plan_hyps; cbv zeta.
  split; [intros index thread Found; split; [exact (proj1 (proj2 (th_range index thread Found)))|exact (th_block index thread Found)]|].
  split; [exact pool_unique|].
  split; [exact pool_bound_contexts|].
  split; [exact pool_fresh|].
  split; [exact disjoint|].
  split; [intros b l p b' l' p' A c O1 O2; eapply (gp_kowns_unique plan T galloc goff wgalloc wgoff grid); eassumption|].
  split; [intros A b l p c R; eapply (gp_kreadonly_unowned plan T galloc goff wgalloc wgoff grid); eassumption|].
  split; [intros index thread _; exact (gp_kstart'_initial plan T params rows scfg sctx E0 thread)|].
  split; [intros index thread ph control Found _ Start;
    exact (gp_kstart_views' threads plan T params rows scfg sctx E0 expected_views th_state th_views index thread ph control
      Found Start)|].
  split; [intros index thread Found; exact (gp_kready_initial plan T rows memory galloc goff wgalloc wgoff grid zalloc zoff
    serial_mid serial_end (block_of_thread thread))|].
  split.
  - intros index thread ph control fz Found Ph Start Ready Headers.
    destruct ph as [|[|[|ph]]]; [| | |exfalso; lia].
    + eapply gp_kthread_phase0'; eassumption.
    + eapply gp_kthread_phase1_src; try eassumption.
      * intros i t F; exact (proj1 (th_context i t F)).
      * intros i t F; destruct (th_range i t F) as [L B]; split; [exact L|exact (proj1 B)].
    + eapply gp_kthread_phase2_src; try eassumption.
      * intros i t F; exact (proj1 (th_context i t F)).
      * intros i t F; destruct (th_range i t F) as [L B]; split; [exact L|exact (proj1 B)].
  - intros block ph fz fz' starts Ph.
    destruct ph as [|[|[|ph]]]; [| | |exfalso; lia].
    + intros; eapply gp_kready_step0'; eassumption.
    + exact (ready_step1 block fz fz' starts).
    + exact (ready_step2 block fz fz' starts).
Qed.
End Assemble.
