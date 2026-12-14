(** * Phase A's per-thread kernel facts for the [loop.map_group_pipeline] kernel (#1639 step 3b, item (3)).
    PlanThreadA's [th_kernelA] (PlanIterA2's kernel side of a thread's phase-A environment
    [EA = gp_envA envP ..]) from a thread's entry environment [env0] (Thread.gp_thread_entry: the arguments off
    the workgroup copies), the pass facts and the allocation links:
    - [EA i1 = None], [EA] extends [envP], [gr_dfree]: PlanFreshEnv, gpf_defs, gpf_ids, gpf_inds;
    - the views bodyA loads/stores are bound: a redirected body loads a [Lv] view (a parameter) or a staged
      entry's copy ([gp_regionb_loads]) and stores a kept intermediate or a duplicate's copy (PlanThreadA);
    - [ts] views' allocation/offset are [galloc]/[goff] (StageEnv.gp_alloc_holds, [gp_env_agrees]); the
      duplicates' copies' are [wgalloc b]/[wgoff] ([th_wt], the workgroup realisation);
    - a load reads a read-only allocation (a [Lv] parameter, [param_readonly]) or z's copy, owned in phase 0. *)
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
  StoreEvents Fresh PlanKernel DenseTop StageEnv PlanThreadB PlanThreadA PlanFreshEnv PrefixX.
Import ListNotations.
Open Scope Z_scope.

(** ** Loads of a redirected body: a [Lv] view or a staged entry's workgroup copy (generic). *)
Lemma gp_rename_load : forall i r v idx, vector_rename_instruction (fun x => x) i = Some (LoadInstruction r v idx) ->
  exists r0 idx0, i = LoadInstruction r0 v idx0.
Proof.
  intros i r v idx E; destruct i; cbn in E; try discriminate; injection E as _ -> _; eauto.
Qed.

Lemma gp_find_in : forall entries v e, gr_find entries v = Some e -> In e entries /\ ge_view e = v.
Proof.
  intros entries v e Fd; unfold gr_find in Fd; destruct (find_some _ _ Fd) as [I E].
  apply Nat.eqb_eq in E; exact (conj I E).
Qed.

Fixpoint gp_regionb_loads iw scope Lv Sv entries dups Rm Dm (body:structured_region) {struct body} :
  forall facts renamed,
  gr_regionb iw scope (fun x => x) Lv Sv entries dups Rm Dm facts body renamed = true ->
  forall v, In v (gp_load_views renamed) -> Lv v = true \/ exists e, In e entries /\ v = ge_wview e.
Proof.
  intros facts renamed C v I.
  destruct body as [kind ids|instruction following].
  - cbn [gr_regionb] in C; apply andb_true_iff in C as [E _]; apply structured_region_equalb_spec in E; subst renamed;
      destruct I.
  - cbn [gr_regionb] in C.
    destruct (gr_staged entries instruction) eqn:Stg; [|destruct (gr_dup dups instruction) eqn:Dup].
    + destruct instruction as [| res w indices| | | | | | | | | |]; try discriminate.
      destruct indices as [|idx [|]]; try discriminate.
      destruct (gr_find entries w) as [e|] eqn:Fd; [|discriminate].
      destruct (gp_find_in _ _ _ Fd) as [Ie _].
      unfold gr_redirectb in C.
      destruct renamed as [|i1 f1]; try discriminate; destruct i1 as [t op ops| | | | | | | | | | |]; try discriminate.
      destruct ops as [|a [|b' []]]; try discriminate.
      destruct f1 as [|i2 f2]; try discriminate; destruct i2 as [|res' w' ixs| | | | | | | | | |]; try discriminate.
      destruct ixs as [|t' []]; try discriminate.
      repeat rewrite andb_true_iff in C.
      destruct C as [[[[[[[[[_ _] _] _] _] W] _] _] _] K].
      apply Nat.eqb_eq in W; subst w'.
      cbn [gp_load_views app] in I; destruct I as [<-|I].
      * right; exists e; split; [exact Ie|reflexivity].
      * exact (gp_regionb_loads iw scope Lv Sv entries dups Rm Dm following _ _ K v I).
    + destruct instruction as [| | v0 x0 indices| | | | | | | | |]; try discriminate.
      destruct indices as [|idx [|]]; try discriminate.
      destruct (gr_dfind dups v0) as [e|] eqn:Fd; [|discriminate].
      unfold gr_dupb in C.
      destruct renamed as [|i1 f1]; try discriminate; destruct i1 as [| |v1 x1 ix1| | | | | | | | |]; try discriminate.
      destruct ix1 as [|i1 []]; try discriminate.
      destruct f1 as [|i2 f2]; try discriminate; destruct i2 as [t op ops| | | | | | | | | | |]; try discriminate.
      destruct ops as [|a [|b' []]]; try discriminate.
      destruct f2 as [|i3 f3]; try discriminate; destruct i3 as [| |w' x'' ixs| | | | | | | | |]; try discriminate.
      destruct ixs as [|t' []]; try discriminate.
      repeat rewrite andb_true_iff in C; destruct C as [_ K].
      cbn [gp_load_views app] in I.
      exact (gp_regionb_loads iw scope Lv Sv entries dups Rm Dm following _ _ K v I).
    + destruct renamed as [|instruction' following']; [discriminate|].
      apply andb_true_iff in C as [H K].
      cbn [gp_load_views] in I; apply in_app_or in I as [I|I];
        [|exact (gp_regionb_loads iw scope Lv Sv entries dups Rm Dm following _ _ K v I)].
      destruct instruction as [|r0 v0 idx0| | | | | | |c rs ts yes no|lo hi st ind args init rs ts nested| |];
        destruct instruction' as [|r1 v1 idx1| | | | | | |c' rs' ts' yes' no'|lo' hi' st' ind' args' init' rs' ts' nested'| |];
        cbn in I; try contradiction; try discriminate.
      all: first
        [ repeat rewrite andb_true_iff in H; destruct H as [[[_ _] Y] N];
          apply in_app_or in I as [I|I];
            [exact (gp_regionb_loads iw scope Lv Sv entries dups Rm Dm yes _ _ Y v I)|
             exact (gp_regionb_loads iw scope Lv Sv entries dups Rm Dm no _ _ N v I)]
        | repeat rewrite andb_true_iff in H; destruct H as [[_ _] Nn];
          exact (gp_regionb_loads iw scope Lv Sv entries dups Rm Dm nested _ _ Nn v I)
        | apply andb_true_iff in H as [P Ok];
          match type of P with context [certify_scoped_primitive ?s ?r ?i ?j] =>
            destruct (certify_scoped_primitive s r i j) as [[_ R]|]; [|discriminate] end;
          destruct (gp_rename_load _ _ _ _ R) as [r2 [idx2 E]]; try discriminate E;
          injection E as _ -> _; destruct I as [<-|[]]; cbn in Ok; left; exact Ok
        | apply andb_true_iff in H as [P Ok];
          match type of P with context [certify_scoped_primitive ?s ?r ?i ?j] =>
            destruct (certify_scoped_primitive s r i j) as [[_ R]|]; [|discriminate] end;
          cbn in R; discriminate R ].
Qed.

Section KernelA.
Variables (threads:list barrier_thread) (plan:group_pipeline_plan) (T:Z) (params:list (nat*runtime_type)) (rows:Z).
Variables (galloc:nat -> nat) (goff:nat -> Z) (wgalloc:Z -> nat -> nat) (wgoff:nat -> Z) (grid:Z).
Variables (schema:input_contract_schema) (Rm:Z) (sbody:structured_region) (zpos:nat) (padw:Z).
Variables (values:list runtime_binding) (arguments:list kernel_argument).
Local Notation F := (gpp_F plan).
Local Notation N := (gpp_next plan).
Local Notation KA := (gpp_KA plan).
Local Notation ts := (gpp_ts plan).
Local Notation dups := (gpp_dupsA plan).
Local Notation bodyA := (gpp_bodyA plan).
Local Notation E0 := (argument_environment arguments).
Local Notation env0 thread := (coalesced_entry_environment thread).
Local Notation owns := (gp_kowns plan T galloc goff wgalloc wgoff grid).
Local Notation readonly := (gp_kreadonly plan galloc wgalloc grid).
Local Notation col thread := (gp_col_of plan (thread_block thread)).
Local Notation act thread := (gp_active_of plan (thread_block thread) rows).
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
Hypothesis param_readonly : forall v b dv, gp_lvA plan v = true -> E0 v = Some b -> runtime_view_layout b = Some dv ->
  readonly (view_allocation dv).

Lemma gp_ids : NoDup (gp_all_ids params plan).
Proof. exact (gpf_ids _ _ _ _ _ _ facts). Qed.

Lemma gp_soundA : gpp_entriesA plan = firstn 1 (gpp_entriesB plan) /\ dups = skipn 1 (gpp_entriesB plan) /\
  gr_regionb Index64 (gpp_scope plan) (fun x => x) (gp_lvA plan) (gp_svA plan) (gpp_entriesA plan) dups Rm
    (gpp_D plan) (gpp_factsA plan) (gkf_body1 F) bodyA = true.
Proof.
  destruct (group_pipeline_check_sound _ _ _ _ _ _ _ check) as [_ [EA [Dp [_ [_ [_ [_ [_ [RA _]]]]]]]]].
  exact (conj EA (conj Dp RA)).
Qed.

Lemma gp_entry_frame : forall index thread, nth_error threads index = Some thread ->
  forall id, ~ In id (map ge_wview (gpp_entriesB plan)) -> env0 thread id = E0 id.
Proof. exact th_frame. Qed.

(** Parameters and workgroup copies are looked up in [EA] as in the entry environment. *)
Lemma gp_EA_outer : forall index thread envP, nth_error threads index = Some thread ->
  gp_prefix_env plan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP ->
  forall id, In id (map fst params ++ map ge_wview (gpp_entriesB plan)) -> EA envP thread id = env0 thread id.
Proof.
  intros index thread envP Found Env id I.
  pose proof gp_ids as Nd; unfold gp_all_ids in Nd; rewrite app_assoc in Nd.
  assert (NK : ~ In id (gp_kernel_ids plan)) by (intro J; exact (gp_nodup_app_disj _ _ _ Nd I J)).
  rewrite gp_kernel_ids_split in NK.
  assert (Nl : id <> gk_lo1 N) by (intro E; apply NK; rewrite E; apply in_or_app; right; cbn; tauto).
  assert (Nh : id <> gk_hi1 N) by (intro E; apply NK; rewrite E; apply in_or_app; right; cbn; tauto).
  unfold gp_envA, gp_extend; rewrite (proj2 (Nat.eqb_neq _ _) Nh), (proj2 (Nat.eqb_neq _ _) Nl).
  apply (gp_prefix_env_frame _ _ _ _ _ _ _ _ Env); intro J; apply NK; apply in_or_app; left; exact J.
Qed.

Lemma gp_param_E0 : forall index thread envP, nth_error threads index = Some thread ->
  gp_prefix_env plan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP ->
  forall id, In id (map fst params) -> EA envP thread id = E0 id.
Proof.
  intros index thread envP Found Env id I.
  rewrite (gp_EA_outer index thread envP Found Env id (in_or_app _ _ _ (or_introl I))).
  apply (th_frame index thread Found); intro J.
  pose proof gp_ids as Nd; unfold gp_all_ids in Nd.
  exact (gp_nodup_app_disj _ _ _ Nd I (in_or_app _ _ _ (or_introl J))).
Qed.

Lemma gp_body_param : forall w, In w (gp_body_views plan) -> In w (map fst params).
Proof.
  intros w I; destruct (gpf_views _ _ _ _ _ _ facts w I) as [E Fl]; unfold gp_param_flat in Fl.
  destruct (gp_position params w) as [p|] eqn:P; [|discriminate]; exact (gp_position_in _ _ _ P).
Qed.

Lemma gp_body_EA : forall index thread envP, nth_error threads index = Some thread ->
  gp_prefix_env plan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP ->
  forall w, In w (gp_body_views plan) -> exists b dv, EA envP thread w = Some b /\ runtime_view_layout b = Some dv /\
    E0 w = Some b.
Proof.
  intros index thread envP Found Env w I.
  destruct (gp_body_bound params values arguments valid attach schema plan Rm T grid facts w I) as [b [dv [Eb Lb]]].
  exists b, dv; rewrite (gp_param_E0 index thread envP Found Env w (gp_body_param w I)); auto.
Qed.

Lemma gp_wt_EA : forall index thread envP e, nth_error threads index = Some thread ->
  gp_prefix_env plan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP ->
  In e (gpp_entriesB plan) -> exists b dv, EA envP thread (ge_wview e) = Some b /\ runtime_view_layout b = Some dv /\
    view_allocation dv = wgalloc (thread_block thread) (ge_wview e) /\ view_offset dv = wgoff (ge_wview e).
Proof.
  intros index thread envP e Found Env Ie.
  rewrite (gp_EA_outer index thread envP Found Env (ge_wview e) ltac:(apply in_or_app; right; apply in_map; exact Ie)).
  exact (th_wt index thread e Found Ie).
Qed.

Lemma gp_lvA_body : forall v, gp_lvA plan v = true -> In v (gp_body_views plan).
Proof.
  intros v L; unfold gp_lvA in L; apply andb_true_iff in L as [M _].
  unfold gp_body_views; apply in_or_app; left; exact (gp_memb_in _ _ M).
Qed.

Lemma gp_ts_body : forall v, In v ts -> In v (gp_body_views plan).
Proof.
  intros v I; exact (gp_written_body params plan Rm sbody zpos padw
    check v (in_or_app _ _ _ (or_introl I))).
Qed.

Lemma gp_dup_entry : forall e, In e dups -> In e (gpp_entriesB plan).
Proof. intros e I; destruct gp_soundA as [_ [Dp _]]; rewrite Dp in I; exact (gp_in_skipn1 _ _ I). Qed.

Lemma gp_entryA_ez : forall e, In e (gpp_entriesA plan) -> e = gp_ez plan.
Proof.
  intros e I; destruct gp_soundA as [Ea _]; rewrite Ea in I; unfold gp_ez.
  destruct (gpp_entriesB plan) as [|e0 l]; [destruct I|destruct I as [<-|[]]; reflexivity].
Qed.

(** PlanThreadA's [th_kernelA]. *)
Theorem gp_th_kernelA : forall index thread envP, nth_error threads index = Some thread ->
  gp_prefix_env plan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP ->
  EA envP thread (gkf_i1 F) = None /\
  (forall id, envP id <> None -> EA envP thread id = envP id) /\
  (forall k, gr_dfree (gp_extend (EA envP thread) (gkf_i1 F) (ScalarBinding (Bits Index k))) bodyA) /\
  (forall v, In v (gp_load_views bodyA) \/ In v (gp_store_views bodyA) ->
     exists b dv, EA envP thread v = Some b /\ runtime_view_layout b = Some dv) /\
  (forall v, In v ts -> exists b dv, EA envP thread v = Some b /\ runtime_view_layout b = Some dv /\
     view_allocation dv = galloc v /\ view_offset dv = goff v) /\
  (forall e, In e dups -> exists b dv, EA envP thread (ge_wview e) = Some b /\ runtime_view_layout b = Some dv /\
     view_allocation dv = wgalloc (thread_block thread) (ge_wview e) /\ view_offset dv = wgoff (ge_wview e)) /\
  (forall v b dv E i, In v (gp_load_views bodyA) -> EA envP thread v = Some b -> runtime_view_layout b = Some dv ->
     gp_dense32 dv E -> 0 <= i < E ->
     readonly (view_allocation dv) \/
     exists l p, (p < 1)%nat /\ owns (thread_block thread) l p (view_allocation dv) (view_offset dv + i)).
Proof.
  intros index thread envP Found Env.
  pose proof (th_frame index thread Found) as Fr.
  pose proof (gpf_inds _ _ _ _ _ _ facts) as Inds.
  destruct (gp_env_unbound params plan values arguments (env0 thread) attach Fr gp_ids Inds _ _ _ _ envP Env)
    as [L1 [H1 _]].
  destruct gp_soundA as [_ [_ RA]].
  split; [exact (proj1 (gp_envA_unbound params plan values arguments (env0 thread) attach Fr gp_ids Inds _ _ _ _ envP
    _ _ _ Env))|].
  split.
  { intros id S; unfold gp_envA, gp_extend.
    destruct (Nat.eqb id (gk_hi1 N)) eqn:E1; [apply Nat.eqb_eq in E1; subst; contradiction|].
    destruct (Nat.eqb id (gk_lo1 N)) eqn:E2; [apply Nat.eqb_eq in E2; subst; contradiction|reflexivity]. }
  split.
  { intros k x Ix; destruct (proj1 (gpf_defs _ _ _ _ _ _ facts) x Ix) as [Nx Ni].
    unfold gp_extend at 1; rewrite (proj2 (Nat.eqb_neq _ _) Ni).
    assert (Nl : x <> gk_lo1 N) by (intro E; apply Nx; rewrite E; apply gp_lohi_in_ids; cbn; tauto).
    assert (Nh : x <> gk_hi1 N) by (intro E; apply Nx; rewrite E; apply gp_lohi_in_ids; cbn; tauto).
    unfold gp_envA, gp_extend; rewrite (proj2 (Nat.eqb_neq _ _) Nh), (proj2 (Nat.eqb_neq _ _) Nl).
    destruct (gp_ind_unbound params plan values arguments (env0 thread) attach Fr x Nx) as [E0x Np].
    rewrite (gp_prefix_env_frame _ _ _ _ _ _ _ _ Env x Np); exact E0x. }
  split.
  { intros v [I|I].
    - destruct (gp_regionb_loads _ _ _ _ _ _ _ _ _ _ _ RA v I) as [Lv|[e [Ie ->]]].
      + destruct (gp_body_EA index thread envP Found Env v (gp_lvA_body v Lv)) as [b [dv [E [L _]]]]; eauto.
      + rewrite (gp_entryA_ez e Ie) in *.
        assert (Iz : In (gp_ez plan) (gpp_entriesB plan)).
        { pose proof (gp_entryA_ez e Ie) as Ez; subst e; destruct gp_soundA as [Ea _]; rewrite Ea in Ie.
          destruct (gpp_entriesB plan); [destruct Ie|destruct Ie as [<-|[]]; left; reflexivity]. }
        destruct (gp_wt_EA index thread envP _ Found Env Iz) as [b [dv [E [L _]]]]; eauto.
    - destruct (gp_regionb_stores_dups _ _ _ _ _ _ _ _ _ _ _ RA v I) as [Sv|[e [Ie ->]]].
      + destruct (gp_body_EA index thread envP Found Env v (gp_ts_body v (gp_memb_in _ _ Sv))) as [b [dv [E [L _]]]]; eauto.
      + destruct (gp_wt_EA index thread envP e Found Env (gp_dup_entry e Ie)) as [b [dv [E [L _]]]]; eauto. }
  split.
  { intros v Iv.
    destruct (gp_alloc_holds params values arguments valid attach schema plan Rm T grid facts sbody zpos padw check
      galloc goff agree v (in_or_app _ _ _ (or_introl Iv))) as [b [dv [_ [Eb [Lb [_ [Ga Go]]]]]]].
    exists b, dv; rewrite (gp_param_E0 index thread envP Found Env v (gp_body_param v (gp_ts_body v Iv))).
    auto. }
  split.
  { intros e Ie; exact (gp_wt_EA index thread envP e Found Env (gp_dup_entry e Ie)). }
  intros v b dv E i Iv Eb Lb De Ri.
  destruct (gp_regionb_loads _ _ _ _ _ _ _ _ _ _ _ RA v Iv) as [Lv|[e [Ie ->]]].
  - left; apply (param_readonly v b dv Lv); [|exact Lb].
    rewrite <- (gp_param_E0 index thread envP Found Env v (gp_body_param v (gp_lvA_body v Lv))); exact Eb.
  - right; pose proof (gp_entryA_ez e Ie) as Ez; subst e.
    assert (Iz : In (gp_ez plan) (gpp_entriesB plan)).
    { destruct gp_soundA as [Ea _]; rewrite Ea in Ie.
      destruct (gpp_entriesB plan); [destruct Ie|destruct Ie as [<-|[]]; left; reflexivity]. }
    destruct (gp_wt_EA index thread envP _ Found Env Iz) as [b' [dv' [E' [L' [Al Of]]]]].
    rewrite Eb in E'; injection E' as <-; rewrite Lb in L'; injection L' as <-.
    destruct (th_range index thread Found) as [Rl Rb].
    exists (i mod T), 0%nat; split; [lia|].
    split; [exact Rb|split; [apply Z.mod_pos_bound; lia|left; split; [reflexivity|split; [exact Al|]]]].
    exists i; split; [lia|split; [reflexivity|rewrite Of; reflexivity]].
Qed.

(** PlanThreadA's [th_phase_envA], restated over [gp_x_values] (PrefixX; kernel-side X values). *)
Theorem gp_th_phase_envA : forall index thread envP, nth_error threads index = Some thread ->
  gp_prefix_env plan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP ->
  gp_x_values plan (thread_block thread) envP ->
  envP (gkf_lo1 F) = Some (ScalarBinding (Bits Index (KA * col thread))) /\
  envP (gkf_hi1 F) = Some (ScalarBinding (Bits Index (KA * col thread + KA))) /\
  envP (gk_lo1 N) = None /\ envP (gk_hi1 N) = None /\ EA envP thread (gkf_i1 F) = None.
Proof.
  intros index thread envP Found Env [Lo [Hi _]].
  pose proof (th_frame index thread Found) as Fr.
  pose proof (gpf_inds _ _ _ _ _ _ facts) as Inds.
  destruct (gp_env_unbound params plan values arguments (env0 thread) attach Fr gp_ids Inds _ _ _ _ envP Env)
    as [L1 [H1 _]].
  split; [exact Lo|split; [exact Hi|split; [exact L1|split; [exact H1|]]]].
  exact (proj1 (gp_envA_unbound params plan values arguments (env0 thread) attach Fr gp_ids Inds _ _ _ _ envP _ _ _ Env)).
Qed.
End KernelA.
