(** * Phase A of the [loop.map_group_pipeline] kernel with the static hypotheses discharged (#1639 step 3b, item (3)).
    PlanIterA2's Section ThreadA and PlanStep1's Section Step1 take static facts as hypotheses; here they come
    from the pass's checks (mirrors PlanThreadB):
    - [H_check], [D_pos], [H_cr] (entry ranges), [H_cd], [dup_sz] (gp_covered): Form.group_pipeline_check_sound;
    - [stores_ts]: [gp_regionb_stores_dups] (generic: every store of a redirected body is a [Sv] view or a
      duplicate's workgroup copy);
    - [dup_ts], [view_ne]: a duplicated view is stored by phase A's source body, so it is a parameter
      (gpf_views), and no parameter is a workgroup copy (gpf_ids);
    - [H_defs] = gpf_defsA, [H_inj] = gpf_injective, [H_range] = gpf_range, [H_source] = gpf_source,
      [H_create] = gpf_create, [cols_small] = gpf_cols, [T_range] from gpf_threads;
    - [seg_len] = PlanSegLen.gp_seg_len_hyp with [LA := gp_seg_bound (3 * sfuel)].
    - [scope_colA] = PlanScope.gp_scope_colA.
    What remains is per-thread/pool facts (th_*, srcA), [galloc_inj], [wgalloc_injective], [wgalloc_global]
    and [owns_unique]. *)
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
From Kcert.Forms.loop_map_group_pipeline Require Import Form Candidate Total Inject RunSpec PhaseRun PassCheck Extent
  StoreEvents Create Plan PlanKernel PlanReady DenseTop PlanThread12 SourceBody PlanInv PlanSrc PlanStart PlanIterA2 PlanSegLen
  PlanStep2 PlanStep1 PlanThreadB PlanScope Contract.
Import ListNotations.
Open Scope Z_scope.

(** ** Stores of a redirected body: a [Sv] view or a duplicate's workgroup copy (generic over [dups]). *)
Lemma gp_dfind_in : forall dups v e, gr_dfind dups v = Some e -> In e dups /\ ge_view e = v.
Proof.
  intros dups v e Fd; unfold gr_dfind in Fd; destruct (find_some _ _ Fd) as [I E].
  apply Nat.eqb_eq in E; exact (conj I E).
Qed.

Fixpoint gp_regionb_stores_dups iw scope Lv Sv entries dups Rm Dm (body:structured_region) {struct body} :
  forall facts renamed,
  gr_regionb iw scope (fun x => x) Lv Sv entries dups Rm Dm facts body renamed = true ->
  forall v, In v (gp_store_views renamed) -> Sv v = true \/ exists e, In e dups /\ v = ge_wview e.
Proof.
  intros facts renamed C v I.
  destruct body as [kind ids|instruction following].
  - cbn [gr_regionb] in C; apply andb_true_iff in C as [E _]; apply structured_region_equalb_spec in E; subst renamed;
      destruct I.
  - cbn [gr_regionb] in C.
    destruct (gr_staged entries instruction) eqn:Stg; [|destruct (gr_dup dups instruction) eqn:Dup].
    + destruct instruction as [| res w indices| | | | | | | | | |]; try discriminate.
      destruct indices as [|idx [|]]; try discriminate.
      destruct (gr_find entries w) as [e|]; [|discriminate].
      unfold gr_redirectb in C.
      destruct renamed as [|i1 f1]; try discriminate; destruct i1 as [t op ops| | | | | | | | | | |]; try discriminate.
      destruct ops as [|a [|b' []]]; try discriminate.
      destruct f1 as [|i2 f2]; try discriminate; destruct i2 as [|res' w' ixs| | | | | | | | | |]; try discriminate.
      destruct ixs as [|t' []]; try discriminate.
      apply andb_true_iff in C as [_ K].
      cbn [gp_store_views app] in I; exact (gp_regionb_stores_dups iw scope Lv Sv entries dups Rm Dm following _ _ K v I).
    + destruct instruction as [| | v0 x0 indices| | | | | | | | |]; try discriminate.
      destruct indices as [|idx [|]]; try discriminate.
      destruct (gr_dfind dups v0) as [e|] eqn:Fd; [|discriminate].
      destruct (gp_dfind_in _ _ _ Fd) as [Ie Ev].
      unfold gr_dupb in C.
      destruct renamed as [|i1 f1]; try discriminate; destruct i1 as [| |v1 x1 ix1| | | | | | | | |]; try discriminate.
      destruct ix1 as [|i1 []]; try discriminate.
      destruct f1 as [|i2 f2]; try discriminate; destruct i2 as [t op ops| | | | | | | | | | |]; try discriminate.
      destruct ops as [|a [|b' []]]; try discriminate.
      destruct f2 as [|i3 f3]; try discriminate; destruct i3 as [| |w' x'' ixs| | | | | | | | |]; try discriminate.
      destruct ixs as [|t' []]; try discriminate.
      repeat rewrite andb_true_iff in C.
      destruct C as [[[[[[[[[[[[[[V1 _] _] _] _] _] W] _] _] _] _] _] Svv] _] K].
      apply Nat.eqb_eq in V1, W; subst v1 w'.
      cbn [gp_store_views app] in I; destruct I as [<-|[<-|I]].
      * left; exact Svv.
      * right; exists e; split; [exact Ie|reflexivity].
      * exact (gp_regionb_stores_dups iw scope Lv Sv entries dups Rm Dm following _ _ K v I).
    + destruct renamed as [|instruction' following']; [discriminate|].
      apply andb_true_iff in C as [H K].
      cbn [gp_store_views] in I; apply in_app_or in I as [I|I];
        [|exact (gp_regionb_stores_dups iw scope Lv Sv entries dups Rm Dm following _ _ K v I)].
      destruct instruction as [| | v0 x0 idx0| | | | | |c rs ts yes no|lo hi st ind args init rs ts nested| |];
        destruct instruction' as [| | v1 x1 idx1| | | | | |c' rs' ts' yes' no'|lo' hi' st' ind' args' init' rs' ts' nested'| |];
        cbn in I; try contradiction; try discriminate.
      all: first
        [ repeat rewrite andb_true_iff in H; destruct H as [[[_ _] Y] N];
          apply in_app_or in I as [I|I];
            [exact (gp_regionb_stores_dups iw scope Lv Sv entries dups Rm Dm yes _ _ Y v I)|
             exact (gp_regionb_stores_dups iw scope Lv Sv entries dups Rm Dm no _ _ N v I)]
        | repeat rewrite andb_true_iff in H; destruct H as [[_ _] Nn];
          exact (gp_regionb_stores_dups iw scope Lv Sv entries dups Rm Dm nested _ _ Nn v I)
        | apply andb_true_iff in H as [P Ok];
          match type of P with context [certify_scoped_primitive ?s ?r ?i ?j] =>
            destruct (certify_scoped_primitive s r i j) as [[_ R]|]; [|discriminate] end;
          destruct (gp_rename_store _ _ _ _ R) as [x2 [idx2 E]]; try discriminate E;
          injection E as -> _ _; destruct I as [<-|[]]; cbn in Ok;
          destruct (gr_dfind dups v1); [discriminate|left; exact Ok]
        | apply andb_true_iff in H as [P Ok];
          match type of P with context [certify_scoped_primitive ?s ?r ?i ?j] =>
            destruct (certify_scoped_primitive s r i j) as [[_ R]|]; [|discriminate] end;
          cbn in R; discriminate R ].
Qed.

Lemma gp_position_in : forall params id p, gp_position params id = Some p -> In id (map fst params).
Proof.
  induction params as [|[x t] rest IH]; intros id p P; cbn in P; [discriminate|].
  destruct (Nat.eqb x id) eqn:E; [apply Nat.eqb_eq in E; subst; left; reflexivity|].
  destruct (gp_position rest id) as [q|] eqn:Q; [|discriminate]; right; exact (IH id q Q).
Qed.

Lemma gp_nodup_app_disj : forall (l1 l2:list nat) x, NoDup (l1 ++ l2) -> In x l1 -> In x l2 -> False.
Proof.
  induction l1 as [|y l1 IH]; intros l2 x Nd I1 I2; [destruct I1|].
  inversion Nd as [|? ? Ny Nd']; subst.
  destruct I1 as [<-|I1]; [apply Ny; apply in_or_app; right; exact I2|exact (IH l2 x Nd' I1 I2)].
Qed.

Lemma gp_in_skipn1 : forall (l:list gr_entry) e, In e (skipn 1 l) -> In e l.
Proof. intros [|x l] e I; [destruct I|right; exact I]. Qed.

Lemma gp_store_prepend_in : forall pre v x idx rest,
  In v (gp_store_views (gp_prepend pre (RegionDo (StoreInstruction v x [idx]) rest))).
Proof. intros; rewrite gp_store_views_prepend; apply in_or_app; right; left; reflexivity. Qed.

Section Pass.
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
Local Notation ts := (gpp_ts plan).
Local Notation dups := (gpp_dupsA plan).
Local Notation bodyA := (gpp_bodyA plan).
Local Notation LA := (gp_seg_bound (3 * sfuel)).
Local Notation idx v := (Some (ScalarBinding (Bits Index v))).
Local Notation env0 thread := (coalesced_entry_environment thread).
Local Notation owns := (gp_kowns plan T galloc goff wgalloc wgoff grid).
Local Notation readonly := (gp_kreadonly plan galloc wgalloc grid).
Local Notation start := (gp_kstart' plan T params rows scfg sctx E0).
Local Notation ready := (gp_kready plan T rows memory galloc goff wgalloc wgoff grid zalloc zoff serial_mid serial_end).
Local Notation event_ok := (gp_event_ok readonly owns).
Local Notation col thread := (gp_col_of plan (thread_block thread)).
Local Notation act thread := (gp_active_of plan (thread_block thread) rows).
Local Notation EA envP thread :=
  (gp_envA plan envP (thread_lane thread) (KA * col thread) (KA * col thread + KA) (act thread)).
Local Notation nA thread :=
  (gp_count (KA * col thread + thread_lane thread) (if act thread then KA * col thread + KA else KA * col thread) T).
Local Notation word thread := (gp_wordA plan galloc goff wgalloc wgoff (thread_block thread)).

(** Static facts: the pass's two checks. *)
Hypothesis check : group_pipeline_check Index64 sparams sbody zpos Rm padw = Some plan.
Hypothesis facts : gp_pass_facts schema params plan Rm T grid.
(** Remaining static facts. *)
Hypothesis galloc_inj : forall v v', In v ts -> In v' ts -> galloc v = galloc v' -> v = v'.
Hypothesis wgalloc_injective : forall b b' w w', 0 <= b < grid -> 0 <= b' < grid -> In w (gp_wviews plan) ->
  In w' (gp_wviews plan) -> wgalloc b w = wgalloc b' w' -> b = b' /\ w = w'.
Hypothesis wgalloc_global : forall b w v, 0 <= b < grid -> In w (gp_wviews plan) -> In v (gp_written plan) ->
  wgalloc b w <> galloc v.
(** Per-thread facts (PlanIterA2's Section ThreadA). *)
Hypothesis th_context : forall index thread, nth_error threads index = Some thread ->
  check_execution_context Index64 (plan_context settings thread) = Returned tt.
Hypothesis th_range : forall index thread, nth_error threads index = Some thread ->
  0 <= thread_lane thread < T /\ 0 <= thread_block thread < grid.
Hypothesis th_kernelA : forall index thread envP, nth_error threads index = Some thread ->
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
Hypothesis srcA : forall index thread envP fz, nth_error threads index = Some thread ->
  gp_prefix_env plan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP ->
  act thread = true -> ready (block_of_thread thread) 1 fz -> memory_headers_equal memory fz ->
  exists local Etop Reads Wr Dw sig,
    gp_srcA settings memory plan rows galloc goff wgalloc serial_mid Rm sfuel scfg sctx E0
      thread envP fz local Etop Reads Wr Dw sig.

Lemma gp_pass_sound : let F := gpp_F plan in
  gpp_dupsA plan = skipn 1 (gpp_entriesB plan) /\
  Forall (fun e => 0 <= ge_cr e /\ 0 <= ge_cd e /\ 0 < ge_sz e /\
                   ge_cr e * Rm + ge_cd e * gpp_D plan + ge_sz e <= scalar_half Index64 Index) (gpp_entriesB plan) /\
  0 < D /\
  gr_regionb Index64 (gpp_scope plan) (fun x => x) (gp_lvA plan) (gp_svA plan) (gpp_entriesA plan) dups Rm D
    (gpp_factsA plan) (gkf_body1 F) bodyA = true /\
  Forall (gp_covered plan) dups.
Proof.
  destruct (group_pipeline_check_sound _ _ _ _ _ _ _ check) as [_ [_ [Dp [Rg [_ [D0 [_ [_ [RA [_ Cv]]]]]]]]]].
  exact (conj Dp (conj Rg (conj D0 (conj RA Cv)))).
Qed.

Lemma gp_pass_covered : forall e, In e dups -> gp_covered plan e.
Proof. intros e I; destruct gp_pass_sound as [_ [_ [_ [_ Cv]]]]; rewrite Forall_forall in Cv; exact (Cv e I). Qed.

Lemma gp_pass_cr : forall e, In e dups -> 0 <= ge_cr e.
Proof.
  intros e I; destruct gp_pass_sound as [Dp [Rg _]]; rewrite Forall_forall in Rg.
  rewrite Dp in I; exact (proj1 (Rg e (gp_in_skipn1 _ _ I))).
Qed.

Lemma gp_pass_cd : forall e, In e dups -> ge_cd e = KA.
Proof. intros e I; exact (proj1 (gp_pass_covered e I)). Qed.

Lemma gp_pass_dup_sz : forall e, In e dups -> ge_sz e <= KA.
Proof. intros e I; exact (proj1 (proj2 (gp_pass_covered e I))). Qed.

Lemma gp_pass_stores_ts : forall v, In v (gp_store_views bodyA) -> In v ts \/ exists e, In e dups /\ v = ge_wview e.
Proof.
  intros v I; destruct gp_pass_sound as [_ [_ [_ [RA _]]]].
  destruct (gp_regionb_stores_dups _ _ _ _ _ _ _ _ _ _ _ RA v I) as [S|S]; [left; exact (gp_memb_in _ _ S)|right; exact S].
Qed.

(** A duplicated view is a parameter; a workgroup copy is not. *)
Lemma gp_pass_dup_param : forall e, In e dups -> In (ge_view e) (map fst params).
Proof.
  intros e I; destruct (gp_pass_covered e I) as [_ [_ [pre [x [ix [rest [Body _]]]]]]].
  assert (Iv : In (ge_view e) (gp_body_views plan)).
  { unfold gp_body_views; apply in_or_app; right; apply in_or_app; left; rewrite Body; apply gp_store_prepend_in. }
  destruct (gpf_views _ _ _ _ _ _ facts _ Iv) as [E Fl].
  unfold gp_param_flat in Fl; destruct (gp_position params (ge_view e)) as [p|] eqn:P; [|discriminate].
  exact (gp_position_in _ _ _ P).
Qed.

Lemma gp_pass_wview_not_param : forall e, In e dups -> ~ In (ge_wview e) (map fst params).
Proof.
  intros e I Ip; destruct gp_pass_sound as [Dp _].
  pose proof (gpf_ids _ _ _ _ _ _ facts) as Nd; unfold gp_all_ids in Nd.
  apply (gp_nodup_app_disj _ _ _ Nd Ip); apply in_or_app; left; apply in_map.
  rewrite Dp in I; exact (gp_in_skipn1 _ _ I).
Qed.

Lemma gp_pass_view_ne : forall e, In e dups -> ge_view e <> ge_wview e.
Proof.
  intros e I E; apply (gp_pass_wview_not_param e I); rewrite <- E; exact (gp_pass_dup_param e I).
Qed.

Lemma gp_pass_dup_ts : forall e, In e dups -> In (ge_view e) ts.
Proof.
  intros e I.
  pose proof (gpf_create _ _ _ _ _ _ facts e I) as C; unfold gp_createb in C.
  destruct (gp_split_store (ge_view e) bodyA) as [[pre [[x ix] rest]]|] eqn:Sp; [|discriminate].
  pose proof (gp_split_store_sound _ _ _ _ _ _ Sp) as Body.
  assert (Is : In (ge_view e) (gp_store_views bodyA)) by (rewrite Body; apply gp_store_prepend_in).
  destruct (gp_pass_stores_ts _ Is) as [T'|[e' [Ie' E']]]; [exact T'|exfalso].
  apply (gp_pass_wview_not_param e' Ie'); rewrite <- E'; exact (gp_pass_dup_param e I).
Qed.

Lemma gp_pass_TA : 0 < T < 2^62.
Proof. destruct (gpf_threads _ _ _ _ _ _ facts) as [[A B] _]; lia. Qed.

(** PlanIterA2.gp_kiterA_inv with the static hypotheses discharged and LA := gl (3*sfuel). *)
Theorem gp_kiterA_pass : forall index thread envP fz, nth_error threads index = Some thread ->
  gp_prefix_env plan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP ->
  environment_views gp_dense_view envP -> ready (block_of_thread thread) 1 fz ->
  memory_headers_equal memory fz -> gp_src_agree Index64 scfg sctx plan E0 (thread_block thread) envP ->
  let Inv := gp_phase_inv memory fz (serial_mid (thread_block thread)) T (thread_lane thread) (word thread) in
  Inv 0%nat fz /\ forall j m, (j < nA thread)%nat -> Inv j m ->
    exists m' stp local,
      segment_run Index64 cfg (plan_context settings thread) YieldExit [] bodyA
        (gp_iter_env (EA envP thread) (gkf_i1 F) (KA * col thread + thread_lane thread) T j) m stp
        (RegionEnd YieldExit []) local m' /\
      ((forall e, In e (run_events stp) -> event_ok thread 1 e) /\ (length stp <= LA)%nat) /\ Inv (S j) m'.
Proof.
  destruct gp_pass_sound as [_ [_ [D0 [RA _]]]].
  exact (gp_kiterA_inv settings threads memory plan T params rows galloc goff wgalloc wgoff grid zalloc zoff serial_mid
    serial_end Rm sfuel LA scfg sctx E0 (proj1 gp_pass_TA) D0 RA
    (gpf_defsA _ _ _ _ _ _ facts) (gpf_injective _ _ _ _ _ _ facts) (gpf_range _ _ _ _ _ _ facts)
    (gpf_source _ _ _ _ _ _ facts) (gpf_create _ _ _ _ _ _ facts) gp_pass_cr gp_pass_cd galloc_inj
    wgalloc_injective wgalloc_global gp_pass_dup_ts gp_pass_view_ne (gp_scope_colA Index64 sparams sbody zpos Rm padw plan check) gp_pass_stores_ts
    (fun ctx R env m v m' stp ids lc C Run Seg => gp_seg_len_hyp cfg sfuel ctx R env m v m' stp ids lc C Run Seg)
    th_context th_range th_kernelA srcA).
Qed.

(** Pool / ownership facts for Plan.gp_ready_step at ph = 1 (PlanStep1's Section Step1). *)
Hypothesis width : iw = Index64.
Hypothesis loop_ids : gk_lo1 N <> gk_hi1 N.
Hypothesis th_block : forall index thread, nth_error threads index = Some thread ->
  block_of_thread thread = Z.to_N (thread_block thread).
Hypothesis th_cover : forall index thread l, nth_error threads index = Some thread -> 0 <= l < T ->
  exists index' thread', nth_error threads index' = Some thread' /\ thread_block thread' = thread_block thread /\
    thread_lane thread' = l.
Hypothesis pool_unique : forall first second left right, nth_error threads first = Some left ->
  nth_error threads second = Some right -> thread_block left = thread_block right -> thread_lane left = thread_lane right ->
  first = second.
Hypothesis owns_unique : forall b l p b' l' p' A c, owns b l p A c -> owns b' l' p' A c -> b = b' /\ l = l' /\ p = p'.
Hypothesis th_phase_envA : forall index thread envP, nth_error threads index = Some thread ->
  gp_prefix_env plan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP ->
  envP (gkf_lo1 F) = idx (KA * col thread) /\ envP (gkf_hi1 F) = idx (KA * col thread + KA) /\
  envP (gk_lo1 N) = None /\ envP (gk_hi1 N) = None /\ EA envP thread (gkf_i1 F) = None.

(** Plan.gp_ready_step at ph = 1 for [start := gp_kstart'], [ready := gp_kready]. *)
Theorem gp_kready_step1_pass : forall block fz fz' (starts:nat -> thread_control),
  (exists index thread, nth_error threads index = Some thread /\ block_of_thread thread = block) ->
  ready block 1 fz -> memory_headers_equal memory fz -> memory_headers_equal fz fz' ->
  (forall index thread, nth_error threads index = Some thread -> block_of_thread thread = block -> start thread 1 (starts index)) ->
  (forall index thread steps stop final id offset, nth_error threads index = Some thread -> block_of_thread thread = block ->
    phase_run iw cfg (plan_context settings thread) (starts index) fz steps stop final -> at_stop stop = true ->
    cell_writes id offset (run_events steps) <> [] -> phase_cell fz' id offset = phase_cell final id offset) ->
  (forall id offset, (forall index thread steps stop final, nth_error threads index = Some thread -> block_of_thread thread = block ->
    phase_run iw cfg (plan_context settings thread) (starts index) fz steps stop final -> at_stop stop = true ->
    cell_writes id offset (run_events steps) = []) -> phase_cell fz' id offset = phase_cell fz id offset) ->
  ready block 2 fz'.
Proof.
  destruct gp_pass_sound as [_ [_ [D0 _]]].
  exact (gp_kready_step1 settings threads memory plan T params rows galloc goff wgalloc wgoff grid zalloc zoff serial_mid
    serial_end LA scfg sctx E0 width gp_pass_TA D0 (gpf_cols _ _ _ _ _ _ facts) loop_ids gp_pass_dup_sz th_context
    th_range th_block th_cover pool_unique owns_unique th_phase_envA
    (fun index thread envP fz Found Env Views Ready Headers Agree =>
       gp_kiterA_pass index thread envP fz Found Env Views Ready Headers Agree)).
Qed.
End Pass.
