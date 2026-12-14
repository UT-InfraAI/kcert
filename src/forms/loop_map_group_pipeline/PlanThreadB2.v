(** * Phase B's per-thread kernel facts [th_kernel] (#1639 step 3b, phase B).
    PlanThreadA2's route for phase B: Section KernelB has KernelA's variables and hypotheses (with the read-only
    parameter fact stated for [gp_lvB]); [gp_th_kernelB] is PlanThreadB's / PlanOpen's [th_kernel] for
    [EB = gp_envB (gp_envA envP ..) ..]:
    - [EB i2 = None], [EB] extends [envP], [gr_dfree]: PlanFreshEnv, gpf_defs, gpf_ids, gpf_inds;
    - bodyB loads a [Lv] parameter or a staged entry's copy (PlanThreadA2.gp_regionb_loads), stores an output
      (PlanThreadB.gp_regionb_stores);
    - outputs' allocation/offset are [galloc]/[goff] (StageEnv.gp_alloc_holds);
    - a load reads a read-only allocation ([param_readonlyB]) or a copy, owned in phase 0 (z's) or 1 (a duplicate's). *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeMemory FloatingBits StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref KernelArguments AddressBinding LaunchContext ThreadStep
  AccessEvents Trace Interleaving Barrier PhaseAdmission FixedViews.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.memory Require Import IndexProvenance.
From Kcert.Analyses.execution Require Import IterationFootprints ScopedStructuredRenaming StructuredEquality.
From Kcert.Analyses.vector Require Import VectorScalarRenaming.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan PlanBuild PhaseViews SegmentRun ScalarSteps WordCells.
From Kcert.Analyses.coalesce Require Import CoalescedPoolInitialization.
From Kcert.Analyses.samefusion Require Import SameIndexForm SameGroupEffect SameGroupSlice SameGroupKeepForm.
From Kcert.Analyses.groupmap Require Import GroupRedirect.
From Kcert.Forms.row_scan_stage Require Import StagedInitial StagedViews.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Candidate Total Inject RunSpec PassCheck Extent Contract Dense
  StoreEvents Fresh PlanKernel DenseTop StageEnv PlanThreadB PlanThreadA PlanFreshEnv PrefixX PlanThreadA2.
Import ListNotations.
Open Scope Z_scope.

Section KernelB.
Variables (threads:list barrier_thread) (plan:group_pipeline_plan) (T:Z) (params:list (nat*runtime_type)) (rows:Z).
Variables (galloc:nat -> nat) (goff:nat -> Z) (wgalloc:Z -> nat -> nat) (wgoff:nat -> Z) (grid:Z).
Variables (schema:input_contract_schema) (Rm:Z) (sbody:structured_region) (zpos:nat) (padw:Z).
Variables (values:list runtime_binding) (arguments:list kernel_argument).
Local Notation F := (gpp_F plan).
Local Notation N := (gpp_next plan).
Local Notation KA := (gpp_KA plan).
Local Notation ts := (gpp_ts plan).
Local Notation dups := (gpp_dupsA plan).
Local Notation bodyB := (gpp_bodyB plan).
Local Notation KB := (gpp_KB plan).
Local Notation outs := (gpp_outs plan).
Local Notation E0 := (argument_environment arguments).
Local Notation env0 thread := (coalesced_entry_environment thread).
Local Notation owns := (gp_kowns plan T galloc goff wgalloc wgoff grid).
Local Notation readonly := (gp_kreadonly plan galloc wgalloc grid).
Local Notation col thread := (gp_col_of plan (thread_block thread)).
Local Notation act thread := (gp_active_of plan (thread_block thread) rows).
Local Notation EB envP thread :=
  (gp_envB plan (gp_envA plan envP (thread_lane thread) (KA * col thread) (KA * col thread + KA) (act thread))
     (thread_lane thread) (KB * col thread) (KB * col thread + KB) (act thread)).
Local Notation EA envP thread :=
  (gp_envA plan envP (thread_lane thread) (KA * col thread) (KA * col thread + KA) (act thread)).

Hypothesis check : group_pipeline_check Index64 params sbody zpos Rm padw = Some plan.
Hypothesis facts : gp_pass_facts schema params plan Rm T grid.
Hypothesis valid : runtime_arguments_valid Index64 (map snd params) values.
Hypothesis attach : attach_arguments params values = Returned arguments.
(** Thread.gp_thread_entry: the entry environment is the arguments off the workgroup copies. *)
Hypothesis th_frame : forall index thread, nth_error threads index = Some thread ->
  forall id, ~ In id (map ge_wview (gpp_entriesB plan)) -> env0 thread id = E0 id.
Hypothesis th_range : forall index thread, nth_error threads index = Some thread ->
  0 <= thread_lane thread < T /\ 0 <= thread_block thread < grid.
(** Allocation links: kept intermediates/outputs (StageEnv), workgroup copies, read-only parameters. *)
Hypothesis agree : gp_env_agrees arguments plan galloc goff.
Hypothesis th_wt : forall index thread e, nth_error threads index = Some thread -> In e (gpp_entriesB plan) ->
  exists b dv, env0 thread (ge_wview e) = Some b /\ runtime_view_layout b = Some dv /\
    view_allocation dv = wgalloc (thread_block thread) (ge_wview e) /\ view_offset dv = wgoff (ge_wview e).
Hypothesis param_readonlyB : forall v b dv, gp_lvB plan v = true -> E0 v = Some b -> runtime_view_layout b = Some dv ->
  readonly (view_allocation dv).


Lemma gp_idsB : NoDup (gp_all_ids params plan).
Proof. exact (gpf_ids _ _ _ _ _ _ facts). Qed.

Lemma gp_soundB : gpp_dupsA plan = skipn 1 (gpp_entriesB plan) /\
  gr_regionb Index64 (gpp_scope plan) (fun x => x) (gp_lvB plan) (gp_svB plan) (gpp_entriesB plan) [] Rm
    (gpp_D plan) (gpp_factsB plan) (gkf_body2 F) bodyB = true.
Proof.
  destruct (group_pipeline_check_sound _ _ _ _ _ _ _ check) as [_ [_ [Dp [_ [_ [_ [_ [_ [_ [RB _]]]]]]]]]].
  exact (conj Dp RB).
Qed.

(** Parameters and workgroup copies are looked up in [EB] as in the entry environment. *)
Lemma gp_EB_outer : forall index thread envP, nth_error threads index = Some thread ->
  gp_prefix_env plan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP ->
  forall id, In id (map fst params ++ map ge_wview (gpp_entriesB plan)) -> EB envP thread id = env0 thread id.
Proof.
  intros index thread envP Found Env id I.
  pose proof gp_idsB as Nd; unfold gp_all_ids in Nd; rewrite app_assoc in Nd.
  assert (NK : ~ In id (gp_kernel_ids plan)) by (intro J; exact (gp_nodup_app_disj _ _ _ Nd I J)).
  rewrite gp_kernel_ids_split in NK.
  assert (Lh : forall x, In x [gk_lo1 N; gk_hi1 N; gk_lo2 N; gk_hi2 N] -> id <> x)
    by (intros x Ix E; apply NK; rewrite E; apply in_or_app; right; apply in_or_app; right; exact Ix).
  pose proof (proj2 (Nat.eqb_neq _ _) (Lh (gk_lo1 N) ltac:(cbn; tauto))) as Q1.
  pose proof (proj2 (Nat.eqb_neq _ _) (Lh (gk_hi1 N) ltac:(cbn; tauto))) as Q2.
  pose proof (proj2 (Nat.eqb_neq _ _) (Lh (gk_lo2 N) ltac:(cbn; tauto))) as Q3.
  pose proof (proj2 (Nat.eqb_neq _ _) (Lh (gk_hi2 N) ltac:(cbn; tauto))) as Q4.
  unfold gp_envB, gp_envA, gp_extend; cbv beta; rewrite Q4, Q3, Q2, Q1.
  apply (gp_prefix_env_frame _ _ _ _ _ _ _ _ Env); intro J; apply NK; apply in_or_app; left; exact J.
Qed.

Lemma gp_param_E0B : forall index thread envP, nth_error threads index = Some thread ->
  gp_prefix_env plan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP ->
  forall id, In id (map fst params) -> EB envP thread id = E0 id.
Proof.
  intros index thread envP Found Env id I.
  rewrite (gp_EB_outer index thread envP Found Env id (in_or_app _ _ _ (or_introl I))).
  apply (th_frame index thread Found); intro J.
  pose proof gp_idsB as Nd; unfold gp_all_ids in Nd.
  exact (gp_nodup_app_disj _ _ _ Nd I (in_or_app _ _ _ (or_introl J))).
Qed.

Lemma gp_body_paramB : forall w, In w (gp_body_views plan) -> In w (map fst params).
Proof.
  intros w I; destruct (gpf_views _ _ _ _ _ _ facts w I) as [E Fl]; unfold gp_param_flat in Fl.
  destruct (gp_position params w) as [p|] eqn:P; [|discriminate]; exact (gp_position_in _ _ _ P).
Qed.

Lemma gp_body_EB : forall index thread envP, nth_error threads index = Some thread ->
  gp_prefix_env plan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP ->
  forall w, In w (gp_body_views plan) -> exists b dv, EB envP thread w = Some b /\ runtime_view_layout b = Some dv.
Proof.
  intros index thread envP Found Env w I.
  destruct (gp_body_bound params values arguments valid attach schema plan Rm T grid facts w I) as [b [dv [Eb Lb]]].
  exists b, dv; rewrite (gp_param_E0B index thread envP Found Env w (gp_body_paramB w I)); auto.
Qed.

Lemma gp_wt_EB : forall index thread envP e, nth_error threads index = Some thread ->
  gp_prefix_env plan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP ->
  In e (gpp_entriesB plan) -> exists b dv, EB envP thread (ge_wview e) = Some b /\ runtime_view_layout b = Some dv /\
    view_allocation dv = wgalloc (thread_block thread) (ge_wview e) /\ view_offset dv = wgoff (ge_wview e).
Proof.
  intros index thread envP e Found Env Ie.
  rewrite (gp_EB_outer index thread envP Found Env (ge_wview e) ltac:(apply in_or_app; right; apply in_map; exact Ie)).
  exact (th_wt index thread e Found Ie).
Qed.

Lemma gp_lvB_body : forall v, gp_lvB plan v = true -> In v (gp_body_views plan).
Proof.
  intros v L; unfold gp_lvB in L; apply andb_true_iff in L as [M _].
  unfold gp_body_views; rewrite !in_app_iff; right; right; left; exact (gp_memb_in _ _ M).
Qed.

Lemma gp_outs_body : forall v, In v outs -> In v (gp_body_views plan).
Proof.
  intros v I; exact (gp_written_body params plan Rm sbody zpos padw check v (in_or_app _ _ _ (or_intror I))).
Qed.

(** PlanThreadB's / PlanOpen's [th_kernel]. *)
Theorem gp_th_kernelB : forall index thread envP, nth_error threads index = Some thread ->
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
Proof.
  intros index thread envP Found Env.
  pose proof (th_frame index thread Found) as Fr.
  pose proof (gpf_inds _ _ _ _ _ _ facts) as Inds.
  destruct (gp_env_unbound params plan values arguments (env0 thread) attach Fr gp_idsB Inds _ _ _ _ envP Env)
    as [L1 [H1 [L2 [H2 _]]]].
  destruct gp_soundB as [Dp RB].
  split.
  { apply (gp_envB_unbound params plan values arguments (env0 thread) attach Fr gp_idsB Inds _ _ _ _ envP _ _ _ _ Env).
    intros id A B; unfold gp_envA, gp_extend; rewrite (proj2 (Nat.eqb_neq _ _) B), (proj2 (Nat.eqb_neq _ _) A);
      reflexivity. }
  split.
  { intros id S; unfold gp_envB, gp_envA, gp_extend.
    destruct (Nat.eqb id (gk_hi2 N)) eqn:E1; [apply Nat.eqb_eq in E1; subst; contradiction|].
    destruct (Nat.eqb id (gk_lo2 N)) eqn:E2; [apply Nat.eqb_eq in E2; subst; contradiction|].
    destruct (Nat.eqb id (gk_hi1 N)) eqn:E3; [apply Nat.eqb_eq in E3; subst; contradiction|].
    destruct (Nat.eqb id (gk_lo1 N)) eqn:E4; [apply Nat.eqb_eq in E4; subst; contradiction|reflexivity]. }
  split.
  { intros k x Ix; destruct (proj2 (gpf_defs _ _ _ _ _ _ facts) x Ix) as [Nx Ni].
    unfold gp_extend at 1; rewrite (proj2 (Nat.eqb_neq _ _) Ni).
    assert (Lh : forall y, In y [gk_lo1 N; gk_hi1 N; gk_lo2 N; gk_hi2 N] -> x <> y)
      by (intros y Iy E; apply Nx; rewrite E; apply gp_lohi_in_ids; exact Iy).
    pose proof (proj2 (Nat.eqb_neq _ _) (Lh (gk_lo1 N) ltac:(cbn; tauto))) as Q1.
    pose proof (proj2 (Nat.eqb_neq _ _) (Lh (gk_hi1 N) ltac:(cbn; tauto))) as Q2.
    pose proof (proj2 (Nat.eqb_neq _ _) (Lh (gk_lo2 N) ltac:(cbn; tauto))) as Q3.
    pose proof (proj2 (Nat.eqb_neq _ _) (Lh (gk_hi2 N) ltac:(cbn; tauto))) as Q4.
    unfold gp_envB, gp_envA, gp_extend; cbv beta; rewrite Q4, Q3, Q2, Q1.
    destruct (gp_ind_unbound params plan values arguments (env0 thread) attach Fr x Nx) as [E0x Np].
    rewrite (gp_prefix_env_frame _ _ _ _ _ _ _ _ Env x Np); exact E0x. }
  split.
  { intros v [I|I].
    - destruct (gp_regionb_loads _ _ _ _ _ _ _ _ _ _ _ RB v I) as [Lv|[e [Ie ->]]].
      + exact (gp_body_EB index thread envP Found Env v (gp_lvB_body v Lv)).
      + destruct (gp_wt_EB index thread envP e Found Env Ie) as [b [dv [E [L _]]]]; eauto.
    - pose proof (gp_regionb_stores _ _ _ _ _ _ _ _ _ _ RB v I) as Sv; unfold gp_svB in Sv.
      exact (gp_body_EB index thread envP Found Env v (gp_outs_body v (gp_memb_in _ _ Sv))). }
  split.
  { intros v Iv.
    destruct (gp_alloc_holds params values arguments valid attach schema plan Rm T grid facts sbody zpos padw check
      galloc goff agree v (in_or_app _ _ _ (or_intror Iv))) as [b [dv [_ [Eb [Lb [_ [Ga Go]]]]]]].
    exists b, dv; rewrite (gp_param_E0B index thread envP Found Env v (gp_body_paramB v (gp_outs_body v Iv))).
    auto. }
  intros v b dv E i Iv Eb Lb De Ri.
  destruct (gp_regionb_loads _ _ _ _ _ _ _ _ _ _ _ RB v Iv) as [Lv|[e [Ie ->]]].
  - left; apply (param_readonlyB v b dv Lv); [|exact Lb].
    rewrite <- (gp_param_E0B index thread envP Found Env v (gp_body_paramB v (gp_lvB_body v Lv))); exact Eb.
  - right.
    destruct (gp_wt_EB index thread envP e Found Env Ie) as [b' [dv' [E' [L' [Al Of]]]]].
    rewrite Eb in E'; injection E' as <-; rewrite Lb in L'; injection L' as <-.
    destruct (th_range index thread Found) as [Rl Rb].
    assert (Ez : e = gp_ez plan \/ In e (gpp_dupsA plan)).
    { rewrite Dp; unfold gp_ez; destruct (gpp_entriesB plan) as [|e0 l]; [destruct Ie|].
      destruct Ie as [<-|Ie]; [left; reflexivity|right; exact Ie]. }
    destruct Ez as [->|Id].
    + exists (i mod T), 0%nat; split; [lia|].
      split; [exact Rb|split; [apply Z.mod_pos_bound; lia|left; split; [reflexivity|split; [exact Al|]]]].
      exists i; split; [lia|split; [reflexivity|rewrite Of; reflexivity]].
    + exists (i mod T), 1%nat; split; [lia|].
      split; [exact Rb|split; [apply Z.mod_pos_bound; lia|right; left; split; [reflexivity|]]].
      exists e; split; [exact Id|split; [exact Al|]].
      exists i; split; [lia|split; [reflexivity|rewrite Of; reflexivity]].
Qed.
End KernelB.
