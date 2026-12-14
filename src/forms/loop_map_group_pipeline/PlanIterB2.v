(** * PlanThread12's [iterB] for the [loop.map_group_pipeline] kernel (#1639 step 3b, item (2), phase B).
    Thread (block b, lane l), phase B from the block's frozen memory [fz] ([gp_kready] at ph = 2). The invariant is
    the shared [PlanInv.gp_phase_inv memory fz (serial_end b) T l (gp_wordB ..)]: iteration j (column offset
    o = l + j*T) writes exactly the output words of column [KB*d + o], with the bytes of [serial_end b].
    [gp_kiterB] is [iterB] with the extra premise [gp_src_agree] (PlanStart.gp_kstart' carries it). The source side
    of block b is the hypothesis [srcB] ([gp_srcB]: the source column environment, the serial memories of the
    phase-B loop and their cell facts, GroupRedirect's section facts); the kernel side is [th_*]. Each iteration is
    PlanIterB.gp_kiter_step. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeMemory StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AddressBinding LaunchContext ThreadStep AccessEvents
  Trace Interleaving Barrier FixedViews.
From Kcert.Analyses.memory Require Import IndexProvenance.
From Kcert.Analyses.execution Require Import IterationFootprints.
From Kcert.Analyses.phases Require Import PhaseRun PlanBuild SegmentRun WordCells.
From Kcert.Analyses.coalesce Require Import CoalescedPoolInitialization.
From Kcert.Analyses.samefusion Require Import SameGroupEffect SameGroupSlice SameGroupKeepForm.
From Kcert.Analyses.groupmap Require Import GroupRedirect.
From Kcert.Analyses.phases Require Import PhasePlan PhaseViews ScalarSteps.
From Kcert.Forms.row_scan_stage Require Import StagedInitial StagedViews.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Total Inject PassCheck SourceBody RunSpec DenseTop
  StoreEvents Plan PlanKernel PlanReady PlanInv PlanSrc PlanIterB.
Import ListNotations.
Open Scope Z_scope.

(** The phase-B word of block [b] at column offset [o] (STATUS "Phase invariant (phase A/B agents)"). *)
Definition gp_wordB (plan:group_pipeline_plan) (galloc:nat -> nat) (goff:nat -> Z) (b o:Z) (A:nat) (c:Z) (sA:nat) (sc:Z)
    : Prop :=
  exists v a, In v (gpp_outs plan) /\ A = galloc v /\
    gp_store_affine (gp_colB_facts (gpp_F plan)) (gpp_bodyB plan) v = Some a /\ 0 <= o < gpp_KB plan /\
    c = goff v + affine_value a (b / gpp_D plan) (gpp_KB plan * (b mod gpp_D plan) + o) /\ sA = A /\ sc = c.

Lemma gp_wordB_inj : forall plan galloc goff b, gp_injectiveb plan = true -> 0 <= b -> 0 < gpp_D plan ->
  (forall v v', In v (gpp_outs plan) -> In v' (gpp_outs plan) -> galloc v = galloc v' -> v = v') ->
  forall o o' A c sA sc sA' sc', gp_wordB plan galloc goff b o A c sA sc -> gp_wordB plan galloc goff b o' A c sA' sc' -> o = o'.
Proof.
  intros plan galloc goff b HI Rb D0 Ginj o o' A c sA sc sA' sc'
    [v [a [Iv [Av [Sa [Ro [Ec _]]]]]]] [v' [a' [Iv' [Av' [Sa' [Ro' [Ec' _]]]]]]].
  assert (v' = v) as -> by (apply Ginj; [exact Iv'|exact Iv|congruence]).
  rewrite Sa in Sa'; injection Sa' as <-.
  unfold gp_injectiveb in HI; apply andb_true_iff in HI as [_ HB]; rewrite forallb_forall in HB.
  pose proof (HB v Iv) as J; unfold gp_injb in J; unfold gp_store_affine in Sa.
  destruct (gp_split_store v (gpp_bodyB plan)) as [[pre [[x idx] rest]]|]; [|discriminate].
  rewrite Sa in J; repeat rewrite andb_true_iff in J; destruct J as [_ [Col Row]].
  apply Z.eqb_eq in Col; apply Z.leb_le in Row.
  pose proof (Z.mod_pos_bound b (gpp_D plan) D0) as Md.
  pose proof (Z.div_pos b (gpp_D plan) Rb D0) as Dv.
  assert (W : affine_value a (b / gpp_D plan) (gpp_KB plan * (b mod gpp_D plan) + o) =
              affine_value a (b / gpp_D plan) (gpp_KB plan * (b mod gpp_D plan) + o'))
    by (rewrite Ec in Ec'; apply Z.add_reg_l in Ec'; exact Ec').
  assert (M1 : gpp_KB plan * (b mod gpp_D plan) <= gpp_KB plan * (gpp_D plan - 1)) by (apply Z.mul_le_mono_nonneg_l; lia).
  assert (M0 : 0 <= gpp_KB plan * (b mod gpp_D plan)) by (apply Z.mul_nonneg_nonneg; lia).
  assert (M2 : gpp_KB plan * (gpp_D plan - 1) = gpp_KB plan * gpp_D plan - gpp_KB plan) by ring.
  destruct (gp_inj_value a (gpp_KB plan * gpp_D plan) (b / gpp_D plan) (b / gpp_D plan) (gpp_KB plan * (b mod gpp_D plan) + o) (gpp_KB plan * (b mod gpp_D plan) + o') Col Row Dv Dv
    ltac:(clear - M0 M1 M2 Ro; lia) ltac:(clear - M0 M1 M2 Ro'; lia) W) as [_ E]; apply Z.add_reg_l in E; exact E.
Qed.

Lemma gp_count_lt : forall lo hi T j, 0 < T -> (j < gp_count lo hi T)%nat -> lo + Z.of_nat j * T < hi.
Proof.
  intros lo hi T j RT L; unfold gp_count in L.
  set (q := (hi - lo + T - 1) / T) in L.
  assert (Q : Z.of_nat j + 1 <= q) by lia.
  pose proof (Z.mul_div_le (hi - lo + T - 1) T RT) as M; fold q in M.
  assert (T * (Z.of_nat j + 1) <= T * q) by (apply Z.mul_le_mono_nonneg_l; lia).
  nia.
Qed.

Lemma gp_loc_cell : forall x y id z, mem_loc x id z = mem_loc y id z -> phase_cell x id z = phase_cell y id z.
Proof.
  intros x y id z E; unfold mem_loc, phase_cell in *.
  destruct (x id), (y id); cbn in E; try discriminate; [injection E as E; exact E|reflexivity].
Qed.

Section ThreadB.
Variables (settings:interleaving_settings) (threads:list barrier_thread) (memory:byte_memory).
Variables (plan:group_pipeline_plan) (T:Z) (params:list (nat*runtime_type)) (rows:Z).
Variables (galloc:nat -> nat) (goff:nat -> Z) (wgalloc:Z -> nat -> nat) (wgoff:nat -> Z) (grid:Z) (zalloc:nat) (zoff:Z).
Variables serial_mid serial_end:Z -> byte_memory.
Variables (Rm:Z) (sfuel LB:nat) (scfg:byte_memory_config) (sctx:thread_execution_context) (E0:runtime_environment).
Local Notation cfg := (settings_memory settings).
Local Notation F := (gpp_F plan).
Local Notation D := (gpp_D plan).
Local Notation KA := (gpp_KA plan).
Local Notation KB := (gpp_KB plan).
Local Notation outs := (gpp_outs plan).
Local Notation bodyB := (gpp_bodyB plan).
Local Notation env0 thread := (coalesced_entry_environment thread).
Local Notation owns := (gp_kowns plan T galloc goff wgalloc wgoff grid).
Local Notation readonly := (gp_kreadonly plan galloc wgalloc grid).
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
Local Notation Ls local k := (gp_extend local (gkf_i2 (gpp_F plan)) (ScalarBinding (Bits Index k))).
Local Notation word thread := (gp_wordB plan galloc goff (thread_block thread)).

(** The source side of block b's phase B, for a thread's phase start. *)
Definition gp_srcB (thread:barrier_thread) (envP:runtime_environment) (fz:byte_memory) (local Etop:runtime_environment)
    (Reads Wr Dw:nat -> Prop) (sig:nat -> byte_memory) : Prop :=
  let b := thread_block thread in let r := gp_row_of plan b in let d := gp_col_of plan b in
  gp_src_local Index64 scfg sctx plan E0 b local /\ 0 <= r < Rm /\
  (forall v, gp_lvB plan v = true -> gr_in Etop Reads v) /\
  (forall v, gp_svB plan v = true -> gr_in Etop Wr v) /\
  (forall e, In e (gpp_entriesB plan) -> gr_entry_ok Index64 Etop (EB envP thread) Wr r d e) /\
  (forall id, Reads id -> ~ Dw id) /\
  (forall v b0 dv, gp_svB plan v = true -> Etop v = Some b0 -> runtime_view_layout b0 = Some dv -> ~ Dw (view_allocation dv)) /\
  existing_bindings_preserved Etop local /\ local (gkf_i2 F) = None /\
  (forall k, KB * d <= k < KB * d + KB -> sk_models Index64 Rm D r d (gpp_factsB plan) (Ls local k)) /\
  (forall k, KB * d <= k < KB * d + KB -> affine_environment_models Index64 r k (gp_colB_facts F) (Ls local k)) /\
  (forall o, (o < Z.to_nat KB)%nat -> eval_region_in_context sfuel Index64 cfg (plan_context settings thread) YieldExit []
     (gkf_body2 F) (Ls local (KB * d + Z.of_nat o)) (sig o) = Returned ([], sig (S o))) /\
  (forall o m, (o < Z.to_nat KB)%nat -> memory_headers_equal memory m ->
     (forall A off, (forall v, In v outs -> A <> galloc v) -> phase_cell m A off = phase_cell fz A off) ->
     rmem Index64 cfg (plan_context settings thread) (gpp_entriesB plan) Etop (EB envP thread) Reads r d (sig o) m) /\
  (forall o A c i, (o < Z.to_nat KB)%nat -> word thread (Z.of_nat o) A c A c -> 0 <= i < 4 ->
     phase_cell (serial_end b) A (4 * c + i) = phase_cell (sig (S o)) A (4 * c + i) /\
     phase_cell (sig o) A (4 * c + i) = phase_cell fz A (4 * c + i)) /\
  (forall v, In v outs -> ~ Dw (galloc v)).

Hypothesis T_range : 0 < T.
Hypothesis D_pos : 0 < D.
Hypothesis H_check : gr_regionb Index64 (gpp_scope plan) (fun x => x) (gp_lvB plan) (gp_svB plan) (gpp_entriesB plan) []
  Rm D (gpp_factsB plan) (gkf_body2 F) bodyB = true.
Hypothesis H_defs : NoDup (gr_defs bodyB).
Hypothesis H_inj : gp_injectiveb plan = true.
Hypothesis H_range : gp_range_facts plan Rm.
Hypothesis H_source : gp_source_facts plan.
Hypothesis galloc_inj : forall v v', In v outs -> In v' outs -> galloc v = galloc v' -> v = v'.
Hypothesis scope_colB : forall id ex, In (id, ex) (gp_colB_facts F) -> In id (gpp_scope plan).
Hypothesis stores_outs : forall v, In v (gp_store_views bodyB) -> In v outs.
Hypothesis seg_len : forall ctx R env m v m' stp ids lc, check_execution_context Index64 ctx = Returned tt ->
  eval_region_in_context (3 * sfuel) Index64 cfg ctx YieldExit [] R env m = Returned (v, m') ->
  segment_run Index64 cfg ctx YieldExit [] R env m stp (RegionEnd YieldExit ids) lc m' -> (length stp <= LB)%nat.
Hypothesis th_context : forall index thread, nth_error threads index = Some thread ->
  check_execution_context Index64 (plan_context settings thread) = Returned tt.
Hypothesis th_range : forall index thread, nth_error threads index = Some thread ->
  0 <= thread_lane thread < T /\ 0 <= thread_block thread < grid.
(** Kernel side of a thread's phase-B environment (views are envP's; scalars added by envA/envB are fresh). *)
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
  exists local Etop Reads Wr Dw sig, gp_srcB thread envP fz local Etop Reads Wr Dw sig.

Theorem gp_kiterB_inv : forall index thread envP fz, nth_error threads index = Some thread ->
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
Proof.
  intros index thread envP fz Found Env Views Ready Headers Agree Inv.
  destruct (th_range index thread Found) as [Rl Rb].
  pose proof (Z.mod_pos_bound (thread_block thread) D D_pos) as Rd.
  split; [exact (gp_phase_inv_zero memory fz _ T _ _ T_range Headers)|].
  intros j m Lj I.
  assert (Act : act thread = true).
  { destruct (act thread) eqn:A; [reflexivity|exfalso].
    pose proof (gp_count_lt _ _ T j T_range Lj); nia. }
  pose proof Lj as Lj'; rewrite Act in Lj'.
  pose proof (gp_count_lt _ _ T j T_range Lj') as Lo.
  set (o := thread_lane thread + Z.of_nat j * T).
  assert (Ro : 0 <= o < KB) by (unfold o; nia).
  set (k := KB * col thread + thread_lane thread + Z.of_nat j * T).
  assert (Ko : k = KB * col thread + o) by (unfold k, o; ring).
  set (o' := Z.to_nat o).
  assert (Oo : Z.of_nat o' = o) by (unfold o'; rewrite Z2Nat.id; lia).
  assert (Lo' : (o' < Z.to_nat KB)%nat) by lia.
  destruct (th_kernel index thread envP Found Env) as [Ki2 [KEB [Kfree [Kviews [Kouts Kreads]]]]].
  destruct (srcB index thread envP fz Found Env Act Ready Headers) as [local [Etop [Reads [Wr [Dw [sig Src]]]]]].
  destruct Src as [Sloc [Rr [RL [RS [RE [RR [RD [Spres [Si2 [Ssk [Saff [Sruns [Srmem [Scells SDw]]]]]]]]]]]]]].
  assert (agree' : forall id, In id (gpp_scope plan) -> local id <> None -> EB envP thread id = local id).
  { intros id S N; rewrite <- (Agree local Sloc id S N); apply KEB; rewrite (Agree local Sloc id S N); exact N. }
  pose proof (Sruns o' Lo') as Run; rewrite Oo, <- Ko in Run.
  assert (Mem : rmem Index64 cfg (plan_context settings thread) (gpp_entriesB plan) Etop (EB envP thread) Reads
    (gp_row_of plan (thread_block thread)) (col thread) (sig o') m).
  { apply (Srmem o' m Lo' (proj1 I)); intros A off NA; apply (proj1 (proj2 I)).
    intros o2 c sA sc _ [v [a [Iv [Av _]]]]; exfalso; exact (NA v Iv Av). }
  pose proof (gp_views_envB gp_dense_view plan _ (thread_lane thread) (KB * col thread) (KB * col thread + KB) (act thread) Views)
    as DenseB.
  assert (Rk : KB * col thread <= k < KB * col thread + KB) by lia.
  destruct (gp_kiter_step cfg (plan_context settings thread) (th_context index thread Found) plan Rm galloc goff
    (gp_row_of plan (thread_block thread)) (col thread) Etop (EB envP thread) local Reads Wr Dw sfuel LB H_check H_defs
    H_inj H_range H_source Rr Rd galloc_inj scope_colB RL RS RE RR RD Spres Si2 Ki2 agree' Ssk Saff Kfree Kviews
    stores_outs DenseB Kouts (fun R env m0 v m1 stp ids lc => seg_len _ R env m0 v m1 stp ids lc (th_context index thread Found))
    k (sig o') (sig (S o')) m Rk Run Mem) as [m' [stp [lc [Seg [Len [GE [Cls Mem']]]]]]].
  assert (Wk : forall v a, In v outs -> gp_store_affine (gp_colB_facts F) bodyB v = Some a ->
     word thread o (galloc v) (goff v + affine_value a (gp_row_of plan (thread_block thread)) k) (galloc v)
       (goff v + affine_value a (gp_row_of plan (thread_block thread)) k)).
  { intros v a Iv Sa; exists v, a; split; [exact Iv|split; [reflexivity|split; [exact Sa|split; [exact Ro|]]]].
    split; [|split; reflexivity]; rewrite Ko; reflexivity. }
  pose proof (gp_wordB_inj plan galloc goff (thread_block thread) H_inj (proj1 Rb) D_pos galloc_inj) as WInj.
  exists m', stp, lc; split; [exact Seg|split; [split; [|exact Len]|]].
  - intros e Ie; unfold gp_event_ok.
    destruct (Cls e Ie) as [[Mr [v [b0 [dv [E [i [Iv [B0 [L0 [De [Al [Wd [Ri Off]]]]]]]]]]]]]|
                            [Mw [v [a [Iv [Sa [Al [Wd Off]]]]]]]].
    + destruct (Kreads v b0 dv E i Iv B0 L0 De Ri) as [Ro0|[l' [p [Lp Ow]]]].
      * left; split; [exact Mr|rewrite Al; exact Ro0].
      * right; exists (view_offset dv + i); split; [exact Wd|split; [exact Off|right; split; [exact Mr|]]].
        exists l', p; split; [exact Lp|rewrite Al; exact Ow].
    + right; exists (goff v + affine_value a (gp_row_of plan (thread_block thread)) k).
      split; [exact Wd|split; [exact Off|left; split; [exact Mw|]]].
      rewrite Al; split; [exact Rb|split; [exact Rl|right; right; right; split; [reflexivity|]]].
      exists v, a, o; split; [exact Iv|split; [reflexivity|split; [exact Sa|split; [exact Ro|split]]]].
      * unfold o; rewrite Z.mod_add by lia; apply Z.mod_small; exact Rl.
      * rewrite Ko; reflexivity.
  - apply (gp_phase_inv_step memory fz (serial_end (thread_block thread)) T (thread_lane thread) (word thread) WInj j m m'
      T_range Rl I).
    + intros id; destruct I as [H0 _]; destruct GE as [_ [G2 _]]; pose proof (H0 id); pose proof (G2 id).
      unfold mem_hdr in *; congruence.
    + intros A off Nw; rewrite Mem'; apply apply_writes_untouched.
      destruct (gp_cell_writes_cases A off (run_events stp)) as [Nil|[e [Ie W]]]; [exact Nil|exfalso].
      pose proof (Seg FinishThread) as R1.
      destruct (Cls e Ie) as [[Mr [v [b0 [dv [E [i [Iv [B0 [L0 [De [Al [Wd [Ri Off]]]]]]]]]]]]]|
                              [Mw [v [a [Iv [Sa [Al [Wd Off]]]]]]]].
      * destruct (gp_write_event_word Index64 cfg _ _ _ _ _ _ e A off R1 Ie W Wd) as [Mw' _]; congruence.
      * destruct (gp_write_event_word Index64 cfg _ _ _ _ _ _ e A off R1 Ie W Wd) as [_ [Ae Cov]].
        rewrite Al in Ae; subst A.
        apply (Nw _ _ _ (Wk v a Iv Sa)); lia.
    + intros A c sA sc i Wd Ri.
      pose proof Wd as [v [a [Iv [Av [Sa [_ [Ec [-> ->]]]]]]]].
      assert (Wd' : word thread (Z.of_nat o') A c A c) by (rewrite Oo; exact Wd).
      destruct (Scells o' A c i Lo' Wd' Ri) as [Ca Cb].
      destruct GE as [_ [_ [_ G4]]].
      assert (NDw : ~ Dw A) by (rewrite Av; exact (SDw v Iv)).
      destruct (G4 A (4 * c + i) NDw) as [[S1 S2]|S3].
      * rewrite (gp_loc_cell _ _ _ _ S2), Ca, (gp_loc_cell _ _ _ _ S1), Cb.
        apply (proj1 (proj2 I)); intros o2 c2 sA2 sc2 Dn W2 Rng.
        pose proof (gp_cell_word c c2 i Ri Rng) as ->.
        pose proof (WInj _ _ _ _ _ _ _ _ W2 Wd) as ->.
        destruct Dn as [[_ Lt] _]; unfold o in Lt; lia.
      * rewrite <- (gp_loc_cell _ _ _ _ S3); symmetry; exact Ca.
Qed.
End ThreadB.
