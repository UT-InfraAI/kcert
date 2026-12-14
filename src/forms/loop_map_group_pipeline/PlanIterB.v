(** * One phase-B iteration of a [loop.map_group_pipeline] kernel thread (#1639 step 3b, item (2), phase B).
    Column [k] of the group (row [r], column block [d]): the source runs its phase-B body [gkf_body2] at
    [i2 = k] in the environment [Ls k] (the source's column environment [local], StageChain.gp_group_run)
    from the serial memory [sig] to [sig']; the kernel runs the redirected body [gpp_bodyB] at [i2 = k] in its
    phase-B top environment [EB] ([Ek k]) from [m]. From GroupRedirect.gr_region_forward / gr_region_effect,
    Events.region_segment, StoreEvents.store_split_events (with PlanSegDet.gp_segment_det),
    DenseTop.gp_event_word_top and the exact store index (PassCheck gpf_range / gpf_source, Inject gp_injb):
    [gp_kiter_step] gives the kernel's segment, its length bound, the group effect against the source and the
    class of every event: a read of a dense load view of the body, or a 4-byte write of output [v] at word
    [goff v + affine_value a r k]. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
  RuntimeMemory StructuredIR.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep AccessEvents Trace FixedViews.
From Kcert.Analyses.memory Require Import IndexProvenance.
From Kcert.Analyses.execution Require Import IterationFootprints ScopedStructuredRenaming.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.samefusion Require Import SameGroupEffect SameGroupRegion SameGroupSlice SameGroupKeepForm.
From Kcert.Analyses.groupmap Require Import GroupRedirect.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun WordCells.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Total Create Events StoreEvents Inject PassCheck SourceBody
  SourceFrame RunSpec DenseTop PlanKernel PlanSegDet.
Import ListNotations.
Open Scope Z_scope.

Lemma gp_extend_fresh_preserves : forall env x v, env x = None -> existing_bindings_preserved env (gp_extend env x v).
Proof.
  intros env x v N id w B; unfold gp_extend; destruct (Nat.eqb id x) eqn:E; [apply Nat.eqb_eq in E; subst; congruence|exact B].
Qed.

Lemma gp_extend_view : forall env x s id b d, gp_extend env x (ScalarBinding s) id = Some b ->
  runtime_view_layout b = Some d -> env id = Some b.
Proof.
  intros env x s id b d B L; unfold gp_extend in B; destruct (Nat.eqb id x); [injection B as <-; discriminate|exact B].
Qed.

Lemma gp_lookup_nil : forall env ids, lookup_bindings env ids = Returned [] -> ids = [].
Proof.
  intros env [|x ids] L; [reflexivity|exfalso]; cbn [lookup_bindings] in L.
  destruct (env x); [|discriminate]; destruct (lookup_bindings env ids); cbn [bind_execution] in L; discriminate.
Qed.

Section KIter.
Variables (cfg:byte_memory_config) (ctx:thread_execution_context).
Hypothesis Ctx : check_execution_context Index64 ctx = Returned tt.
Variables (plan:group_pipeline_plan) (Rm:Z) (galloc:nat -> nat) (goff:nat -> Z) (r d:Z).
Variables (Etop EB local:runtime_environment) (Reads Wr Dw:nat -> Prop) (sfuel LB:nat).
Local Notation F := (gpp_F plan).
Local Notation D := (gpp_D plan).
Local Notation KB := (gpp_KB plan).
Local Notation outs := (gpp_outs plan).
Local Notation bodyB := (gpp_bodyB plan).
Local Notation Ek k := (gp_extend EB (gkf_i2 (gpp_F plan)) (ScalarBinding (Bits Index k))).
Local Notation Ls k := (gp_extend local (gkf_i2 (gpp_F plan)) (ScalarBinding (Bits Index k))).

(** Static facts of the plan (Form check, PassCheck). *)
Hypothesis H_check : gr_regionb Index64 (gpp_scope plan) (fun x => x) (gp_lvB plan) (gp_svB plan) (gpp_entriesB plan) []
  Rm D (gpp_factsB plan) (gkf_body2 F) bodyB = true.
Hypothesis H_defs : NoDup (gr_defs bodyB).
Hypothesis H_inj : gp_injectiveb plan = true.
Hypothesis H_range : gp_range_facts plan Rm.
Hypothesis H_source : gp_source_facts plan.
Hypothesis H_r : 0 <= r < Rm.
Hypothesis H_d : 0 <= d < D.
Hypothesis galloc_inj : forall v v', In v outs -> In v' outs -> galloc v = galloc v' -> v = v'.
Hypothesis scope_colB : forall id ex, In (id, ex) (gp_colB_facts F) -> In id (gpp_scope plan).
(** GroupRedirect's section facts for phase B (no duplicated stores). *)
Hypothesis R_load : forall v, gp_lvB plan v = true -> gr_in Etop Reads v.
Hypothesis R_store : forall v, gp_svB plan v = true -> gr_in Etop Wr v.
Hypothesis R_entries : forall e, In e (gpp_entriesB plan) -> gr_entry_ok Index64 Etop EB Wr r d e.
Hypothesis R_reads : forall id, Reads id -> ~ Dw id.
Hypothesis R_storeDw : forall v b dv, gp_svB plan v = true -> Etop v = Some b -> runtime_view_layout b = Some dv ->
  ~ Dw (view_allocation dv).
(** Environments: the source column environment and the kernel phase-B top environment. *)
Hypothesis src_pres : existing_bindings_preserved Etop local.
Hypothesis src_i2 : local (gkf_i2 F) = None.
Hypothesis ker_i2 : EB (gkf_i2 F) = None.
Hypothesis agree : forall id, In id (gpp_scope plan) -> local id <> None -> EB id = local id.
Hypothesis src_sk : forall k, KB * d <= k < KB * d + KB -> sk_models Index64 Rm D r d (gpp_factsB plan) (Ls k).
Hypothesis src_aff : forall k, KB * d <= k < KB * d + KB -> affine_environment_models Index64 r k (gp_colB_facts F) (Ls k).
Hypothesis dfree : forall k, gr_dfree (Ek k) bodyB.
Hypothesis views : forall v, In v (gp_load_views bodyB) \/ In v (gp_store_views bodyB) ->
  exists b dv, EB v = Some b /\ runtime_view_layout b = Some dv.
Hypothesis stores_outs : forall v, In v (gp_store_views bodyB) -> In v outs.
Hypothesis dense : environment_views gp_dense_view EB.
Hypothesis outs_link : forall v, In v outs -> exists b dv, EB v = Some b /\ runtime_view_layout b = Some dv /\
  view_allocation dv = galloc v /\ view_offset dv = goff v.
(** Step bound of a kernel body segment from its fuel (PlanSegLen). *)
Hypothesis seg_len : forall R env m v m' stp ids lc,
  eval_region_in_context (3 * sfuel) Index64 cfg ctx YieldExit [] R env m = Returned (v, m') ->
  segment_run Index64 cfg ctx YieldExit [] R env m stp (RegionEnd YieldExit ids) lc m' -> (length stp <= LB)%nat.

(** The class of a phase-B iteration event at column [k]. *)
Definition gp_kevent_class (k:Z) (e:byte_access_event) : Prop :=
  (event_mode e = ReadAccess /\ exists v b dv E i, In v (gp_load_views bodyB) /\ EB v = Some b /\
     runtime_view_layout b = Some dv /\ gp_dense32 dv E /\ event_allocation e = view_allocation dv /\
     event_width e = Store32 /\ 0 <= i < E /\ event_offset e = 4 * (view_offset dv + i)) \/
  (event_mode e = WriteAccess /\ exists v a, In v outs /\ gp_store_affine (gp_colB_facts F) bodyB v = Some a /\
     event_allocation e = galloc v /\ event_width e = Store32 /\ event_offset e = 4 * (goff v + affine_value a r k)).

Lemma gp_modulus64 : scalar_modulus Index64 Index = 2^64.
Proof. reflexivity. Qed.

Theorem gp_kiter_step : forall k sig sig' m, KB * d <= k < KB * d + KB ->
  eval_region_in_context sfuel Index64 cfg ctx YieldExit [] (gkf_body2 F) (Ls k) sig = Returned ([], sig') ->
  rmem Index64 cfg ctx (gpp_entriesB plan) Etop EB Reads r d sig m ->
  exists m' stp lc, segment_run Index64 cfg ctx YieldExit [] bodyB (Ek k) m stp (RegionEnd YieldExit []) lc m' /\
    (length stp <= LB)%nat /\ group_effect Dw Wr sig sig' m m' /\
    (forall e, In e (run_events stp) -> gp_kevent_class k e) /\ m' = apply_writes m (run_events stp).
Proof.
  intros k sig sig' m Rk Run1 Mem.
  assert (Rr : 0 <= r <= Rm) by lia.
  assert (Rd : 0 <= d <= D) by lia.
  assert (Inj : scoped_renaming_injective (fun x => In x (gpp_scope plan)) (fun x => x)) by (intros a b _ _ E; exact E).
  assert (Ext1 : existing_bindings_preserved Etop (Ls k))
    by (intros id v B; exact (gp_extend_fresh_preserves local _ _ src_i2 id v (src_pres id v B))).
  pose proof (gp_extend_fresh_preserves EB _ (ScalarBinding (Bits Index k)) ker_i2) as Ext2.
  assert (Agree : gf_env (fun x => In x (gpp_scope plan)) (fun x => x) (Ls k) (Ek k)).
  { intros id S N; cbv beta; unfold gp_extend in *; destruct (Nat.eqb id (gkf_i2 F)); [reflexivity|apply agree; assumption]. }
  assert (Readable : dup_readable [] Etop EB m) by (intros e I; destruct I).
  assert (Hdr : hdr_ok m m) by (intros id; reflexivity).
  destruct (gr_region_forward Index64 cfg ctx Ctx (gpp_scope plan) (fun x => x) (gp_lvB plan) (gp_svB plan) (gpp_entriesB plan) []
    Rm D Etop EB Reads Wr r d Dw Inj R_load R_store R_entries (fun e I => False_ind _ I) R_reads Rr Rd
    (fun e I => False_ind _ I) (NoDup_nil _) (fun e e' a a' I => False_ind _ I) (fun v e a b dv _ _ I => False_ind _ I)
    R_storeDw m (fun e m0 bT argsT v mT m' t I => False_ind _ I) sfuel (3 * sfuel) (gpp_factsB plan) (gkf_body2 F) bodyB
    (Ls k) (Ek k) sig m [] sig' YieldExit [] ltac:(lia) H_check H_defs (dfree k) Ext1 Ext2 Agree (src_sk k Rk) Mem Readable
    Hdr Run1) as [m' Run2].
  destruct (gr_region_effect Index64 cfg ctx Ctx (gpp_scope plan) (fun x => x) (gp_lvB plan) (gp_svB plan) (gpp_entriesB plan) []
    Rm D Etop EB Reads Wr r d Dw Inj R_load R_store R_entries (fun e I => False_ind _ I) R_reads Rr Rd
    (fun e I => False_ind _ I) (NoDup_nil _) (fun e e' a a' I => False_ind _ I) (fun v e a b dv _ _ I => False_ind _ I)
    R_storeDw sfuel (3 * sfuel) (gpp_factsB plan) (gkf_body2 F) bodyB (Ls k) (Ek k) sig m [] sig' [] m' YieldExit []
    H_check Ext1 Ext2 Agree (src_sk k Rk) Mem Readable Run1 Run2) as [_ [GE _]].
  set (LV := fun v => In v (gp_load_views bodyB)).
  set (SV := fun v => In v outs).
  assert (Bound : forall v, In v (gp_load_views bodyB) \/ In v (gp_store_views bodyB) -> view_bound (Ek k) v).
  { intros v I; destruct (views v I) as [b [dv [B L]]]; exists b, dv; split; [|exact L].
    unfold gp_extend; destruct (Nat.eqb v (gkf_i2 F)) eqn:E; [apply Nat.eqb_eq in E; subst; congruence|exact B]. }
  assert (Views : views_ok (Ek k) LV SV bodyB).
  { split; intros v I; split.
    - exact I.
    - exact (Bound v (or_introl I)).
    - exact (stores_outs v I).
    - exact (Bound v (or_intror I)). }
  destruct (region_segment Index64 cfg ctx (Ek k) LV SV Ctx (3 * sfuel) YieldExit [] bodyB (Ek k) m [] m' Views
    (fun id v B => B) Run2) as [stp [ids [lc [Seg [Look [_ Ok]]]]]].
  rewrite (gp_lookup_nil _ _ Look) in Seg.
  exists m', stp, lc; split; [exact Seg|split; [exact (seg_len _ _ _ _ _ _ _ _ Run2 Seg)|split; [exact GE|split]]].
  2: exact (phase_run_memory _ _ _ _ _ _ _ _ (Seg FinishThread)).
  intros e I.
  pose proof (gp_views_extend gp_dense_view EB (gkf_i2 F) (Bits Index k) dense) as DenseK.
  destruct (gp_event_word_top Index64 (Ek k) LV SV e (Ok e I) DenseK)
    as [v [bv [dv [E [i [Tv [Lv [De [Al [Md [Wd [Ri Off]]]]]]]]]]]].
  pose proof (gp_extend_view _ _ _ _ _ _ Tv Lv) as EBv.
  destruct Md as [[Mr LVv]|[Mw SVv]].
  - left; split; [exact Mr|exists v, bv, dv, E, i; split; [exact LVv|split; [exact EBv|split; [exact Lv|split; [exact De|split; [exact Al|split; [exact Wd|split; [exact Ri|exact Off]]]]]]]].
  - right; split; [exact Mw|].
    pose proof H_inj as HI; unfold gp_injectiveb in HI; apply andb_true_iff in HI as [_ HB]; rewrite forallb_forall in HB.
    pose proof (HB v SVv) as Hv.
    destruct (gp_injb_split _ _ _ _ Hv) as [pre [x [idx [rest [a [Sp [Npre [Nrest La]]]]]]]].
    pose proof (gp_split_store_sound _ _ _ _ _ _ Sp) as Shape.
    pose proof Views as Views'; rewrite Shape in Views'.
    pose proof Run2 as Run2'; rewrite Shape in Run2'.
    destruct (store_split_events Index64 cfg ctx Ctx (Ek k) LV SV pre v x idx rest (3 * sfuel) YieldExit [] (Ek k) m [] m'
      Views' Npre Nrest (fun id w B => B) Run2') as [st2 [ids2 [bl2 [rem [L1 [m1 [args [Seg2 [_ [_ [Pre [Args Cls]]]]]]]]]]]].
    rewrite <- Shape in Seg2.
    destruct (gp_segment_det _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seg Seg2) as [<- _].
    destruct (outs_link v SVv) as [b0 [d0 [B0 [L0 [A0 O0]]]]].
    rewrite EBv in B0; injection B0 as <-; rewrite Lv in L0; injection L0 as <-.
    destruct (Cls e I) as [Ok2|Exact].
    + exfalso.
      destruct Ok2 as [w2 [b2 [d2 [T2 [L2 [Al2 [Md2 _]]]]]]].
      destruct Md2 as [[Mr _]|[_ [SV2 Ne]]]; [congruence|].
      pose proof (gp_extend_view _ _ _ _ _ _ T2 L2) as EB2.
      destruct (outs_link w2 SV2) as [b3 [d3 [B3 [L3 [A3 _]]]]].
      rewrite EB2 in B3; injection B3 as <-; rewrite L2 in L3; injection L3 as <-.
      apply Ne; apply galloc_inj; [exact SV2|exact SVv|congruence].
    + assert (AffK : affine_environment_models Index64 r k (gp_colB_facts F) (Ek k)).
      { intros id ex Iin; pose proof (src_aff k Rk id ex Iin) as Hs.
        rewrite (Agree id (scope_colB id ex Iin) ltac:(rewrite Hs; discriminate)); exact Hs. }
      destruct (affine_any_facts_sound pre (3 * sfuel) Index64 cfg ctx r k (gp_colB_facts F) (Ek k) m rem L1 m1 AffK Pre)
        as [ML _].
      assert (AffB : gp_affine_of (gp_colB_facts F) bodyB v = Some a) by (unfold gp_affine_of; rewrite Sp; exact La).
      destruct H_range as [_ HRB]; destruct (HRB v SVv) as [a' [Ea' Ra']].
      destruct H_source as [_ HSB]; destruct (HSB v SVv) as [Eq _].
      rewrite Eq, AffB in Ea'; injection Ea' as <-.
      pose proof (gp_injb_column _ _ _ _ _ Hv AffB) as Col.
      assert (Hk : 0 <= k < KB * D) by (clear - Rk H_d; nia).
      pose proof (gp_range_value Rm (KB * D) a r k Ra' Col H_r Hk) as Rg.
      pose proof (affine_fact_exact_index _ _ _ _ _ _ _ ML La ltac:(rewrite gp_modulus64; lia)) as Ei.
      cbn [lookup_scalars] in Args; unfold lookup_scalar in Args; rewrite Ei in Args; cbn [bind_execution] in Args.
      injection Args as Ha.
      destruct (gp_store_word Index64 (Ek k) v args e bv dv E Exact Tv Lv De) as [i' [Ai [_ [Al' [W' [_ Off']]]]]].
      rewrite <- Ha in Ai; injection Ai as Hi.
      exists v, a; split; [exact SVv|split; [unfold gp_store_affine; rewrite Sp; exact La|split; [congruence|split; [exact W'|]]]].
      rewrite Off', O0, Hi; reflexivity.
Qed.
End KIter.
