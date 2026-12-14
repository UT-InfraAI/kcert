(** * Plan.gp_ready_step at ph = 2 for [gp_kstart''] with the static ThreadB hypotheses discharged (#1639 step 3b, phase B).
    PlanThreadB's Section Pass over PlanStep2X: [start := gp_kstart''], and instead of [th_phase_env] the per-thread
    unbound-id facts [th_unbound] (PlanFreshEnv.gp_env_unbound / gp_envA_unbound / gp_envB_unbound). *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeMemory FloatingBits StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AddressBinding LaunchContext ThreadStep AccessEvents Trace
  Interleaving Barrier PhaseAdmission FixedViews.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.memory Require Import IndexProvenance.
From Kcert.Analyses.execution Require Import IterationFootprints ScopedStructuredRenaming StructuredEquality.
From Kcert.Analyses.vector Require Import VectorScalarRenaming.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan PlanBuild PhaseViews SegmentRun ScalarSteps WordCells.
From Kcert.Analyses.coalesce Require Import CoalescedPoolInitialization.
From Kcert.Analyses.samefusion Require Import SameIndexForm SameGroupEffect SameGroupSlice SameGroupKeepForm.
From Kcert.Analyses.groupmap Require Import GroupRedirect.
From Kcert.Forms.row_scan_stage Require Import StagedInitial StagedViews.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Candidate Total Inject RunSpec PhaseRun PassCheck
  StoreEvents Plan PlanKernel PlanReady DenseTop PlanThread12 SourceBody PlanInv PlanSrc PlanStart PlanIterB2 PlanSegLen PlanStep2
  PlanThreadB PlanStartX PrefixX PlanStep2X.
Import ListNotations.
Open Scope Z_scope.

Section PassX.
Variables (settings:interleaving_settings) (threads:list barrier_thread) (memory:byte_memory).
Variables (plan:group_pipeline_plan) (T:Z) (params:list (nat*runtime_type)) (rows:Z).
Variables (galloc:nat -> nat) (goff:nat -> Z) (wgalloc:Z -> nat -> nat) (wgoff:nat -> Z) (grid:Z) (zalloc:nat) (zoff:Z).
Variables serial_mid serial_end:Z -> byte_memory.
Variables (Rm:Z) (sfuel:nat) (scfg:byte_memory_config) (sctx:thread_execution_context) (E0:runtime_environment).
Variables (schema:input_contract_schema) (sparams:list (nat*runtime_type)) (sbody:structured_region) (zpos:nat) (padw:Z).
Local Notation iw := (launch_index_width (settings_limits settings)).
Local Notation cfg := (settings_memory settings).
Local Notation F := (gpp_F plan).
Local Notation N := (gpp_next plan).
Local Notation D := (gpp_D plan).
Local Notation KA := (gpp_KA plan).
Local Notation KB := (gpp_KB plan).
Local Notation outs := (gpp_outs plan).
Local Notation bodyB := (gpp_bodyB plan).
Local Notation LB := (gp_seg_bound (3 * sfuel)).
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

(** Static facts: the pass's two checks. *)
Hypothesis check : group_pipeline_check Index64 sparams sbody zpos Rm padw = Some plan.
Hypothesis facts : gp_pass_facts schema params plan Rm T grid.
(** Remaining static facts. *)
Hypothesis galloc_inj : forall v v', In v outs -> In v' outs -> galloc v = galloc v' -> v = v'.
Hypothesis scope_colB : forall id ex, In (id, ex) (gp_colB_facts F) -> In id (gpp_scope plan).
(** Per-thread facts (PlanIterB2's Section ThreadB). *)
Hypothesis th_context : forall index thread, nth_error threads index = Some thread ->
  check_execution_context Index64 (plan_context settings thread) = Returned tt.
Hypothesis th_range : forall index thread, nth_error threads index = Some thread ->
  0 <= thread_lane thread < T /\ 0 <= thread_block thread < grid.
Hypothesis th_kernel : forall index thread envP, nth_error threads index = Some thread ->
  gp_prefix_env plan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP ->
  EB envP thread (gkf_i2 F) = None /\
  (forall id, envP id <> None -> EB envP thread id = envP id) /\
  (forall k, gr_dfree (gp_extend (EB envP thread) (gkf_i2 F) (ScalarBinding (Bits Index k))) bodyB) /\
  (forall v, In v (gp_load_views bodyB) \/ In v (gp_store_views bodyB) ->
     exists b dv, EB envP thread v = Some b /\ runtime_view_layout b = Some dv) /\
  (forall v, In v outs -> exists b dv, EB envP thread v = Some b /\ runtime_view_layout b = Some dv /\
     view_allocation dv = galloc v /\ view_offset dv = goff v) /\
  (forall v b dv E i, In v (gp_load_views bodyB) -> EB envP thread v = Some b -> runtime_view_layout b = Some dv ->
     gp_dense32 dv E -> 0 <= i < E ->
     readonly (view_allocation dv) \/
     exists l p, (p < 2)%nat /\ owns (thread_block thread) l p (view_allocation dv) (view_offset dv + i)).
Hypothesis srcB : forall index thread envP fz, nth_error threads index = Some thread ->
  gp_prefix_env plan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP ->
  act thread = true -> ready (block_of_thread thread) 2 fz -> memory_headers_equal memory fz ->
  exists local Etop Reads Wr Dw sig,
    gp_srcB settings memory plan rows galloc goff serial_end Rm sfuel scfg sctx E0
      thread envP fz local Etop Reads Wr Dw sig.

Hypothesis width : iw = Index64.
Hypothesis loop_ids : gk_lo2 N <> gk_hi2 N.
Hypothesis th_block : forall index thread, nth_error threads index = Some thread ->
  block_of_thread thread = Z.to_N (thread_block thread).
Hypothesis th_cover : forall index thread l, nth_error threads index = Some thread -> 0 <= l < T ->
  exists index' thread', nth_error threads index' = Some thread' /\ thread_block thread' = thread_block thread /\
    thread_lane thread' = l.
Hypothesis pool_unique : forall first second left right, nth_error threads first = Some left ->
  nth_error threads second = Some right -> thread_block left = thread_block right -> thread_lane left = thread_lane right ->
  first = second.
Hypothesis owns_unique : forall b l p b' l' p' A c, owns b l p A c -> owns b' l' p' A c -> b = b' /\ l = l' /\ p = p'.
(** Unbound ids (PlanFreshEnv). *)
Hypothesis th_unbound : forall index thread envP, nth_error threads index = Some thread ->
  gp_prefix_env plan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP ->
  (envP (gk_lo1 N) = None /\ envP (gk_hi1 N) = None) /\
  (envA envP thread (gk_lo2 N) = None /\ envA envP thread (gk_hi2 N) = None) /\
  envB (envA envP thread) thread (gkf_i2 F) = None.

(** Plan.gp_ready_step at ph = 2 for [start := gp_kstart''], [ready := gp_kready]. *)
Theorem gp_kready_step2_passX : forall block fz fz' (starts:nat -> thread_control),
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
  exact (gp_kready_step2X settings threads memory plan T params rows galloc goff wgalloc wgoff grid zalloc zoff serial_mid
    serial_end LB scfg sctx E0 width (gp_pass_T plan T params grid Rm schema facts)
    (proj1 (gp_pass_regionB plan Rm sparams sbody zpos padw check)) (gpf_cols _ _ _ _ _ _ facts) loop_ids th_context
    th_range th_block th_cover pool_unique owns_unique
    (fun index thread envP Found Env Xv =>
       let '(conj U (conj UA UB)) := th_unbound index thread envP Found Env in
       gp_phase_envB_of plan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP Env Xv U UA UB)
    (gp_kiterB_pass settings threads memory plan T params rows galloc goff wgalloc wgoff grid zalloc zoff serial_mid serial_end
       Rm sfuel scfg sctx E0 schema sparams sbody zpos padw check facts galloc_inj scope_colB th_context th_range th_kernel srcB)).
Qed.
End PassX.
