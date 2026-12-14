(** * P2 (prefix + copy) with source agreement AND the phase-loop bounds (#1639 step 3b; STATUS "route (A)").
    [gp_phase0_run_x] is PrefixAgree.gp_phase0_run_agree with the extra conclusion [gp_x_values plan block envP]
    (PrefixX.gp_prefix_code_x on the P1 run). Section variables: PrefixAgree's Section Run (P2 part included), plus the
    checked source schema [sparams sbody zpos padw] and [check]. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding RuntimeTypes
  Structured StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep AccessEvents Trace KernelArguments Memref.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun SegmentFold WordMemory.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.samefusion Require Import SameGroupKeepForm.
From Kcert.Analyses.groupmap Require Import GroupRedirect.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Candidate Total PassCheck CopyRun RunSpec PrefixRun Fresh PlanSrc
  PrefixAgree PrefixX.
Import ListNotations.
Open Scope Z_scope.

Local Ltac in_any := repeat (first [left; reflexivity | right]).

Section RunX.
Variables (plan:group_pipeline_plan) (T:Z).
Variables (cfg:byte_memory_config) (limits:launch_limits) (launch:launch_context).
Local Notation context := (PhysicalContext limits launch).
Hypothesis checked : check_execution_context Index64 context = Returned tt.
Hypothesis width : launch_index_width limits = Index64.
Local Notation F := (gpp_F plan).
Local Notation N := (gpp_next plan).
Local Notation D := (gpp_D plan).
Variables (params:list (nat * runtime_type)) (block lane rows Rm:Z).
Hypothesis lane_value : gpu_identity_value launch GpuThreadId AxisX = lane.
Hypothesis block_value : gpu_identity_value launch GpuBlockId AxisX = block.
Hypothesis lane_range : 0 <= lane < T.
Hypothesis T_range : 0 < T < 2^62.
Hypothesis D_pos : 0 < D.
Hypothesis block_range : 0 <= block < Rm * D.
Hypothesis grid_range : Rm * D < 2^62.
Hypothesis rows_range : 0 <= rows < 2^64.
Hypothesis total : gp_totalsb Index64 params plan = true.
Hypothesis entries_range : Forall (fun e => 0 <= ge_cr e /\ 0 <= ge_cd e /\ 0 < ge_sz e /\
  ge_cr e * Rm + ge_cd e * D + ge_sz e <= 2^63) (gpp_entriesB plan).
Variable env0 : runtime_environment.
Hypothesis holds0 : gp_holds Index64 env0 (map gp_param_static params).
Hypothesis rows_bound : env0 (gkf_upper F) = Some (ScalarBinding (Bits Index rows)).
Hypothesis fresh0 : forall id, In id (gp_prefix_ids plan Index64) -> env0 id = None.
Hypothesis distinct : NoDup (gp_prefix_ids plan Index64).
Variables (scfg:byte_memory_config) (sctx:thread_execution_context) (E0:runtime_environment).
Hypothesis src_env : gp_src_env E0 env0.
Variables (sparams:list (nat * runtime_type)) (sbody:structured_region) (zpos:nat) (padw:Z).
Hypothesis check : group_pipeline_check Index64 sparams sbody zpos Rm padw = Some plan.


(** *** P2 with source agreement. *)
Variables (ez:gr_entry) (erest:list gr_entry).
Hypothesis ez_head : gpp_entriesB plan = ez :: erest.
Variables (dz dW:memref_descriptor) (Ez:Z) (zdom wdom:memory_domain) (zbase wbase:Z) (zw:Z -> list Z).
Hypothesis z_bind : env0 (gpp_z plan) = Some (FloatingMemrefBinding Binary32 dz).
Hypothesis w_bind : env0 (ge_wview ez) = Some (FloatingMemrefBinding Binary32 dW).
Hypothesis copy_fresh : forall x, In x [gk_e N; gk_g N; gk_v N] -> env0 x = None /\ ~ In x (gp_prefix_ids plan Index64).
Hypothesis copy_distinct : gk_e N <> gk_g N /\ gk_e N <> gk_v N /\ gk_g N <> gk_v N /\
  gpp_z plan <> gk_g N /\ gpp_z plan <> gk_v N /\ gpp_z plan <> gk_e N /\
  ge_wview ez <> gk_g N /\ ge_wview ez <> gk_v N /\ ge_wview ez <> gk_e N /\
  ge_base ez <> gk_e N /\ ge_base ez <> gk_g N /\ ge_base ez <> gk_v N.
Hypothesis z_extent : gp_base_of plan block ez + ge_sz ez <= Ez.
Hypothesis copy_small : Ez + T < 2^62 /\ ge_sz ez + T < 2^62.
Hypothesis copy_apart : view_allocation dz <> view_allocation dW.

Local Notation bz := (gp_base_of plan block ez).
Local Notation hz := (gp_zhi_of plan block rows).

Theorem gp_phase0_run_x : forall m,
  view_at Index64 cfg (execution_access_context context) ReadAccess m dz Ez zdom zbase ->
  view_at Index64 cfg (execution_access_context context) WriteAccess m dW (ge_sz ez) wdom wbase ->
  (forall i, bz <= i < bz + hz -> word_at m (view_allocation dz) i (zw i)) ->
  exists steps envP,
    phase_run Index64 cfg context (initial_thread_control (gp_expected plan T Index64) env0) m steps
      (ThreadRunning ReturnExit [] (gp_after_region plan) envP FinishThread)
      (copy_memory cfg hz T bz dW zw (Z.to_nat (ge_sz ez)) m lane) /\
    run_events steps = copy_events cfg context hz T bz dz dW zdom wdom zbase wbase zw (Z.to_nat (ge_sz ez)) lane /\
    gp_prefix_env plan T params block lane rows env0 envP /\ (length steps <= gp_phase0_len plan T)%nat /\
    gp_src_agree Index64 scfg sctx plan E0 block envP /\ gp_x_values plan block envP.
Proof.
  intros m Vz Vw Wz.
  assert (Ez0 : gp_ez plan = ez) by (unfold gp_ez; rewrite ez_head; reflexivity).
  assert (Iez : In ez (gpp_entriesB plan)) by (rewrite ez_head; left; reflexivity).
  pose proof (proj1 (Forall_forall _ _) entries_range ez Iez) as [Cr [Cd [Sz Bd]]].
  pose proof (r_range plan block Rm D_pos block_range) as Rr; pose proof (dd_range plan block D_pos) as Rd.
  destruct (gp_prefix_run_agree plan T cfg limits launch checked width params block lane rows Rm lane_value block_value
    lane_range T_range D_pos block_range grid_range rows_range total entries_range env0 holds0 rows_bound fresh0 distinct
    scfg sctx E0 src_env m) as [steps1 [envP [Run [Ev [Env [Len1 Agr]]]]]].
  pose proof (gp_prefix_code_x plan T cfg context checked params block lane rows env0 sparams sbody zpos Rm padw check total
    ReturnExit [] m steps1 envP m Run Env) as Xv.
  pose proof Env as Env'.
  destruct Env' as [_ [_ [Etid [_ [ECT [_ [_ [_ [_ [_ [Ezhi [Ebase Frame]]]]]]]]]]]].
  assert (Nz : ~ In (gpp_z plan) (gp_prefix_ids plan Index64)) by (intro I; rewrite (fresh0 _ I) in z_bind; discriminate).
  assert (Nw : ~ In (ge_wview ez) (gp_prefix_ids plan Index64)) by (intro I; rewrite (fresh0 _ I) in w_bind; discriminate).
  assert (Hb : 0 <= bz) by (unfold gp_base_of, gp_row_of, gp_col_of; clear - Cr Cd Rr Rd; nia).
  assert (Hh : 0 <= hz <= ge_sz ez) by (unfold gp_zhi_of; rewrite Ez0; destruct gp_active_of; lia).
  destruct (copy_fresh (gk_e N) ltac:(in_any)) as [Fe Ne].
  destruct (copy_fresh (gk_g N) ltac:(in_any)) as [Fg Ng].
  destruct (copy_fresh (gk_v N) ltac:(in_any)) as [Fv Nv].
  destruct (copy_segment cfg context checked (gk_tid N) (gk_zhi N) (gk_cT N) (gk_e N) (gk_g N) (gk_v N) (ge_base ez)
    (gpp_z plan) (ge_wview ez) envP lane hz T bz dz dW Ez (ge_sz ez) zdom wdom zbase wbase zw
    Etid Ezhi ECT (Ebase ez Iez) ltac:(rewrite Frame by exact Nz; exact z_bind) ltac:(rewrite Frame by exact Nw; exact w_bind)
    ltac:(rewrite Frame by exact Ne; exact Fe) ltac:(rewrite Frame by exact Ng; exact Fg) ltac:(rewrite Frame by exact Nv; exact Fv)
    copy_distinct ltac:(lia) ltac:(lia) Hh Hb z_extent copy_small copy_apart
    (Z.to_nat (ge_sz ez)) m ReturnExit [] (gp_after_region plan) ltac:(lia) (conj Vz (conj Vw Wz)))
    as [steps2 [Seg [Ev2 [_ Len2]]]].
  exists (steps1 ++ steps2), envP; split; [|split; [rewrite run_events_app, Ev, Ev2; reflexivity|split; [exact Env|split]]].
  2: { unfold gp_phase0_len; rewrite Ez0, length_app, Len1; lia. }
  2: exact (conj Agr Xv).
  unfold initial_thread_control; rewrite gp_expected_split; unfold gp_rest_region; rewrite fold_right_app.
  cbn [fold_right].
  specialize (Run (RegionDo (sk_copy plan) (gp_after_region plan))).
  rewrite (sk_copy_loop plan ez erest ez_head) in Run |- *.
  exact (segment_trans Index64 cfg context _ _ _ _ _ _ _ _ _ _ _ _ _ Run Seg FinishThread).
Qed.
End RunX.

