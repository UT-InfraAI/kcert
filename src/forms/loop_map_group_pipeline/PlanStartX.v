(** * The start predicate with the phase-loop bounds (#1639 step 3b; STATUS "route (A)").
    [gp_kstart''] is PlanStart.gp_kstart' with one more LAST conjunct in the phase-1 and phase-2 disjuncts:
    [gp_x_values plan (thread_block thread) envP] (PrefixX: the prefix binds lo1/hi1/lo2/hi2 = K*col (+K)).
    Plan.v can be instantiated with [gp_start := gp_kstart'']; [gp_kstart''_weaken] recovers [gp_kstart'].
    Section Phase0X re-proves PlanStart0's four phase-0 facts for [gp_kstart''] (same Section as PlanStart0's
    Phase0, plus the checked source schema [sparams sbody zpos padw] and [check]). *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes FloatingBits StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AddressBinding LaunchContext ThreadStep AccessEvents Interleaving Barrier
  PhaseAdmission FixedViews.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan PlanBuild PhaseViews WordMemory WordCells ViewAccess.
From Kcert.Spec.machine Require Import TypedStorage.
From Kcert.Analyses.coalesce Require Import CoalescedPoolInitialization.
From Kcert.Analyses.samefusion Require Import SameGroupKeepForm.
From Kcert.Analyses.groupmap Require Import GroupRedirect.
From Kcert.Forms.row_scan_stage Require Import StagedInitial StagedViews.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Candidate Total PassCheck CopyRun RunSpec PrefixRun
  Plan PlanKernel PlanReady DenseTop PlanSrc PrefixAgree PlanStart PlanThread0 PlanStart0 PrefixX PrefixX0.
Import ListNotations.
Open Scope Z_scope.

Section Start.
Variables (plan:group_pipeline_plan) (T:Z) (params:list (nat*runtime_type)) (rows:Z).
Variables (scfg:byte_memory_config) (sctx:thread_execution_context) (E0:runtime_environment).
Local Notation F := (gpp_F plan).
Local Notation KA := (gpp_KA plan).
Local Notation idx v := (Some (ScalarBinding (Bits Index v))).

Definition gp_kstart'' (thread:barrier_thread) (ph:nat) (control:thread_control) : Prop :=
  let b := thread_block thread in let l := thread_lane thread in
  let env0 := coalesced_entry_environment thread in
  (ph = 0%nat /\ control = thread_state (collective_thread thread)) \/
  (ph = 1%nat /\ exists envP, gp_prefix_env plan T params b l rows env0 envP /\
     control = ThreadRunning ReturnExit [] (gp_phaseA_region plan) envP FinishThread /\
     phase_control_views gp_dense_view control /\
     gp_src_agree Index64 scfg sctx plan E0 b envP /\ gp_x_values plan b envP) \/
  (ph = 2%nat /\ exists envP, gp_prefix_env plan T params b l rows env0 envP /\
     envP (gkf_lo1 F) = idx (KA * gp_col_of plan b) /\ envP (gkf_hi1 F) = idx (KA * gp_col_of plan b + KA) /\
     control = ThreadRunning ReturnExit [] (gp_phaseB_region plan)
       (gp_envA plan envP l (KA * gp_col_of plan b) (KA * gp_col_of plan b + KA) (gp_active_of plan b rows)) FinishThread /\
     phase_control_views gp_dense_view control /\
     gp_src_agree Index64 scfg sctx plan E0 b envP /\ gp_x_values plan b envP).

Lemma gp_kstart''_weaken : forall thread ph control,
  gp_kstart'' thread ph control -> gp_kstart' plan T params rows scfg sctx E0 thread ph control.
Proof.
  intros thread ph control [S|[[E [envP [P [C [V [A _]]]]]]|[E [envP [P [L [H [C [V [A _]]]]]]]]]].
  - left; exact S.
  - right; left; split; [exact E|exists envP; exact (conj P (conj C (conj V A)))].
  - right; right; split; [exact E|exists envP; exact (conj P (conj L (conj H (conj C (conj V A)))))].
Qed.

Lemma gp_kstart''_weaken0 : forall thread ph control,
  gp_kstart'' thread ph control -> gp_kstart plan T params rows thread ph control.
Proof.
  intros thread ph control S; exact (gp_kstart'_weaken plan T params rows scfg sctx E0 thread ph control (gp_kstart''_weaken thread ph control S)).
Qed.

(** The phase-1/2 starts carry the bounds. *)
Lemma gp_kstart''_x : forall thread ph control, gp_kstart'' thread ph control -> (ph <> 0)%nat ->
  exists envP, gp_prefix_env plan T params (thread_block thread) (thread_lane thread) rows (coalesced_entry_environment thread) envP /\
    gp_x_values plan (thread_block thread) envP.
Proof.
  intros thread ph control [[E _]|[[_ [envP [P [_ [_ [_ X]]]]]]|[_ [envP [P [_ [_ [_ [_ [_ X]]]]]]]]]] Nz.
  - contradiction.
  - exists envP; exact (conj P X).
  - exists envP; exact (conj P X).
Qed.

Theorem gp_kstart''_initial : forall thread, gp_kstart'' thread 0 (thread_state (collective_thread thread)).
Proof. intros thread; left; split; reflexivity. Qed.
End Start.

Section Phase0X.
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
Local Notation start := (gp_kstart'' plan T params rows scfg sctx E0).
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
Variables (sparams:list (nat * runtime_type)) (sbody:structured_region) (zpos:nat) (padw:Z).
Hypothesis check : group_pipeline_check Index64 sparams sbody zpos Rm padw = Some plan.

Lemma gp_ez_is'' : gp_ez plan = ez.
Proof. unfold gp_ez; rewrite ez_head; reflexivity. Qed.

Lemma ez_in_wviews'' : In (ge_wview ez) (gp_wviews plan).
Proof. unfold gp_wviews; rewrite gp_ez_is''; left; reflexivity. Qed.

(** Plan.gp_start_views for [gp_kstart']. *)
Theorem gp_kstart_views'' : forall index thread ph control, nth_error threads index = Some thread ->
  start thread ph control -> phase_control_views descriptor_injective control.
Proof.
  intros index thread ph control Found Start.
  apply (gp_kstart_views threads plan T params rows expected_views th_state th_views index thread ph control Found).
  exact (gp_kstart''_weaken0 plan T params rows scfg sctx E0 thread ph control Start).
Qed.


(** ** Phase 0 with source agreement. *)
Theorem gp_kphase0'' : forall index thread fz, nth_error threads index = Some thread ->
  ready (block_of_thread thread) 0 fz -> memory_headers_equal memory fz ->
  let b := thread_block thread in let l := thread_lane thread in
  exists dz dW zdom wdom zbase wbase steps envP,
    env0 thread (gpp_z plan) = Some (FloatingMemrefBinding Binary32 dz) /\ view_allocation dz = zalloc /\
    env0 thread (ge_wview ez) = Some (FloatingMemrefBinding Binary32 dW) /\
    view_allocation dW = wgalloc b (ge_wview ez) /\
    phase_run iw cfg (plan_context settings thread) (thread_state (collective_thread thread)) fz steps
      (ThreadRunning ReturnExit [] (gp_after_region plan) envP FinishThread)
      (copy_memory cfg (gp_zhi_of plan b rows) T (gp_base_of plan b ez) dW (gp_word_of fz zalloc)
         (Z.to_nat (ge_sz ez)) fz l) /\
    run_events steps = copy_events cfg (plan_context settings thread) (gp_zhi_of plan b rows) T (gp_base_of plan b ez)
      dz dW zdom wdom zbase wbase (gp_word_of fz zalloc) (Z.to_nat (ge_sz ez)) l /\
    gp_prefix_env plan T params b l rows (env0 thread) envP /\
    (length steps <= gp_phase0_len plan T)%nat /\
    phase_control_views gp_dense_view (ThreadRunning ReturnExit [] (gp_phaseA_region plan) envP FinishThread) /\
    gp_src_agree Index64 scfg sctx plan E0 (thread_block thread) envP /\ gp_x_values plan (thread_block thread) envP.
Proof.
  intros index thread fz Found Ready Headers; cbv zeta.
  destruct (th_context index thread Found) as [Checked [Lane Block]].
  destruct (th_range index thread Found) as [Rl Rb].
  destruct (th_env index thread Found) as [Holds [Rows [Fresh CopyFresh]]].
  destruct (th_z index thread Found) as [dz [Ez [zdom [zbase [Zb [Za [Zv [Zext [Zsmall Zwords]]]]]]]]].
  destruct (th_w index thread Found) as [dW [wdom [wbase [Wb [Wa Wv]]]]].
  destruct Ready as [_ [Kept _]].
  assert (Same : forall A off, phase_cell fz A off = phase_cell memory A off)
    by (intros A off; apply Kept; intros l' p c Lt; lia).
  assert (Apart : view_allocation dz <> view_allocation dW).
  { pose proof (th_grid index thread Found); rewrite Za, Wa; destruct z_readonly as [_ W]; apply W; [lia|exact ez_in_wviews'']. }
  assert (Width : launch_index_width (settings_limits settings) = Index64) by exact width.
  assert (Hz : gp_zhi_of plan (thread_block thread) rows <= ge_sz ez).
  { destruct (proj1 (Forall_forall _ _) entries_range ez ltac:(rewrite ez_head; left; reflexivity)) as [_ [_ [Sz _]]].
    unfold gp_zhi_of; rewrite gp_ez_is''; destruct (gp_active_of plan (thread_block thread) rows); lia. }
  assert (Words : forall i, gp_base_of plan (thread_block thread) ez <= i < gp_base_of plan (thread_block thread) ez + gp_zhi_of plan (thread_block thread) rows ->
    word_at fz (view_allocation dz) i (gp_word_of fz zalloc i)).
  { intros i Ri; rewrite Za; destruct (Zwords i ltac:(lia)) as [bytes W].
    apply (gp_word_of_at _ _ _ bytes); apply (gp_word_at_cells memory); [exact Headers|intros off; apply Same|exact W]. }
  destruct (gp_phase0_run_x plan T cfg (settings_limits settings) (launch thread) Checked Width params (thread_block thread) (thread_lane thread) rows Rm
    Lane Block Rl T_range D_pos Rb grid_range rows_range total entries_range (env0 thread) Holds Rows Fresh distinct scfg sctx E0 (th_src index thread Found) sparams sbody zpos padw check
    ez erest ez_head dz dW Ez zdom wdom zbase wbase (gp_word_of fz zalloc) Zb Wb CopyFresh copy_distinct Zext
    (conj Zsmall sz_small) Apart fz (view_at_headers _ _ _ _ _ _ _ _ _ _ Zv Headers)
    (view_at_headers _ _ _ _ _ _ _ _ _ _ Wv Headers) Words) as [steps [envP [Run [Events [Env [Len [Agr Xv]]]]]]].
  rewrite width, (th_state index thread Found).
  exists dz, dW, zdom, wdom, zbase, wbase, steps, envP.
  split; [exact Zb|split; [exact Za|split; [exact Wb|split; [exact Wa|split; [exact Run|split; [exact Events|split; [exact Env|split; [exact Len|]]]]]]]].
  pose proof (phase_run_views gp_dense_view _ _ _ _ _ _ _ _ Run) as Views.
  specialize (Views (conj expected_views (conj (th_views index thread Found) I))).
  rewrite gp_after_region_split in Views; split; [exact (gp_barrier_next_views _ _ _ _ _ _ _ Views)|exact (conj Agr Xv)].
Qed.

(** The plan's fuel covers phase 0. *)
Hypothesis fuel0 : (gp_phase0_len plan T <= fuel)%nat.

(** Plan.gp_thread_phase at phase 0. *)
Theorem gp_kthread_phase0'' : forall index thread control fz, nth_error threads index = Some thread ->
  start thread 0 control -> ready (block_of_thread thread) 0 fz -> memory_headers_equal memory fz ->
  exists steps stop final, phase_run iw cfg (plan_context settings thread) control fz steps stop final /\
    at_stop stop = true /\ (length steps <= fuel)%nat /\ (forall e, In e (run_events steps) -> event_ok thread 0 e) /\
    ((0 < 2)%nat -> exists next, gp_barrier_stop (gp_ksite plan) gp_kloops 0 stop next /\ start thread 1 next) /\
    (0%nat = 2%nat -> stop = ThreadFinished).
Proof.
  intros index thread control fz Found Start Ready Headers.
  destruct Start as [[_ ->]|[[E _]|[E _]]]; [|discriminate|discriminate].
  destruct (gp_kphase0'' index thread fz Found Ready Headers)
    as [dz [dW [zdom [wdom [zbase [wbase [steps [envP [_ [Za [_ [Wa [Run [Events [Env [Len [Views [Agr Xv]]]]]]]]]]]]]]]]]].
  exists steps, (ThreadRunning ReturnExit [] (gp_after_region plan) envP FinishThread); eexists.
  split; [exact Run|split; [reflexivity|split; [lia|]]].
  split; [intros e Inside; rewrite Events in Inside; eapply gp_kphase0_events; eassumption|].
  split; [|intros E; discriminate].
  intros _; exists (ThreadRunning ReturnExit [] (gp_phaseA_region plan) envP FinishThread); split.
  - rewrite gp_after_region_split; exact (gp_kbarrier_stop plan 0 envP (gp_phaseA_region plan)).
  - right; left; split; [reflexivity|exists envP; split; [exact Env|split; [reflexivity|split; [exact Views|exact (conj Agr Xv)]]]].
Qed.

(** ** The frozen memory after phase 0. *)
Hypothesis th_block : forall index thread, nth_error threads index = Some thread ->
  block_of_thread thread = Z.to_N (thread_block thread).
Hypothesis th_cover : forall index thread l, nth_error threads index = Some thread -> 0 <= l < T ->
  exists index' thread', nth_error threads index' = Some thread' /\ thread_block thread' = thread_block thread /\
    thread_lane thread' = l.
Hypothesis zoff_zero : zoff = 0.

(** Plan.gp_ready_step at ph = 0 for [gp_kstart']. *)
Theorem gp_kready_step0'' : forall block fz fz' (starts:nat -> thread_control),
  (exists index thread, nth_error threads index = Some thread /\ block_of_thread thread = block) ->
  ready block 0 fz -> memory_headers_equal memory fz -> memory_headers_equal fz fz' ->
  (forall index thread, nth_error threads index = Some thread -> block_of_thread thread = block -> start thread 0 (starts index)) ->
  (forall index thread steps stop final id offset, nth_error threads index = Some thread -> block_of_thread thread = block ->
    phase_run iw cfg (plan_context settings thread) (starts index) fz steps stop final -> at_stop stop = true ->
    cell_writes id offset (run_events steps) <> [] -> phase_cell fz' id offset = phase_cell final id offset) ->
  (forall id offset, (forall index thread steps stop final, nth_error threads index = Some thread -> block_of_thread thread = block ->
    phase_run iw cfg (plan_context settings thread) (starts index) fz steps stop final -> at_stop stop = true ->
    cell_writes id offset (run_events steps) = []) -> phase_cell fz' id offset = phase_cell fz id offset) ->
  ready block 1 fz'.
Proof.
  intros block fz fz' starts Ex Ready Headers Headers' Starts Written Unwritten.
  eapply (gp_kready_step0 settings threads memory fuel plan T params rows Rm galloc goff wgalloc wgoff grid zalloc zoff
    serial_mid serial_end ez erest); try eassumption.
  intros index thread Found B; exact (gp_kstart''_weaken0 plan T params rows scfg sctx E0 thread 0 (starts index) (Starts index thread Found B)).
Qed.

End Phase0X.
