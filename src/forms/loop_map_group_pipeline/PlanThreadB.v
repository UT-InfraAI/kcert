(** * Phase B of the [loop.map_group_pipeline] kernel with the static hypotheses discharged (#1639 step 3b, item (3)).
    PlanIterB2's Section ThreadB and PlanStep2's Section Step2 take static facts as hypotheses; here they come
    from the pass's checks:
    - [H_check], [D_pos]: Form.group_pipeline_check_sound; [stores_outs]: [gp_regionb_stores] (phase B has no
      duplicated stores, so every store of the redirected body passes [gr_view_okb]'s [Sv] = [gp_svB]);
    - [H_defs] = gpf_defsB, [H_inj] = gpf_injective, [H_range] = gpf_range, [H_source] = gpf_source,
      [cols_small] = gpf_cols, [T_range] from gpf_threads (PassCheck.gp_pass_facts);
    - [seg_len] = PlanSegLen.gp_seg_len_hyp with [LB := gp_seg_bound (3 * sfuel)].
    What remains is per-thread/pool facts (th_*, srcB), [galloc_inj], [scope_colB] and [owns_unique]. *)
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
  StoreEvents Plan PlanKernel PlanReady DenseTop PlanThread12 SourceBody PlanInv PlanSrc PlanStart PlanIterB2 PlanSegLen PlanStep2.
Import ListNotations.
Open Scope Z_scope.

(** ** Stores of a phase without duplicated stores pass [Sv]. *)
Lemma gp_rename_store : forall i v x idx, vector_rename_instruction (fun x => x) i = Some (StoreInstruction v x idx) ->
  exists x0 idx0, i = StoreInstruction v x0 idx0.
Proof.
  intros i v x idx E; destruct i; cbn in E; try discriminate; injection E as -> _ _; eauto.
Qed.

Fixpoint gp_regionb_stores iw scope Lv Sv entries Rm Dm (body:structured_region) {struct body} : forall facts renamed,
  gr_regionb iw scope (fun x => x) Lv Sv entries [] Rm Dm facts body renamed = true ->
  forall v, In v (gp_store_views renamed) -> Sv v = true.
Proof.
  intros facts renamed C v I.
  destruct body as [kind ids|instruction following].
  - cbn [gr_regionb] in C; apply andb_true_iff in C as [E _]; apply structured_region_equalb_spec in E; subst renamed;
      destruct I.
  - cbn [gr_regionb] in C.
    destruct (gr_staged entries instruction) eqn:Stg; [|destruct (gr_dup [] instruction) eqn:Dup].
    + destruct instruction as [| res w indices| | | | | | | | | |]; try discriminate.
      destruct indices as [|idx [|]]; try discriminate.
      destruct (gr_find entries w) as [e|]; [|discriminate].
      unfold gr_redirectb in C.
      destruct renamed as [|i1 f1]; try discriminate; destruct i1 as [t op ops| | | | | | | | | | |]; try discriminate.
      destruct ops as [|a [|b' []]]; try discriminate.
      destruct f1 as [|i2 f2]; try discriminate; destruct i2 as [|res' w' ixs| | | | | | | | | |]; try discriminate.
      destruct ixs as [|t' []]; try discriminate.
      apply andb_true_iff in C as [_ K].
      cbn [gp_store_views app] in I; exact (gp_regionb_stores iw scope Lv Sv entries Rm Dm following _ _ K v I).
    + exfalso; destruct instruction; cbn in Dup; try discriminate; destruct indices as [|? [|]]; discriminate.
    + destruct renamed as [|instruction' following']; [discriminate|].
      apply andb_true_iff in C as [H K].
      cbn [gp_store_views] in I; apply in_app_or in I as [I|I];
        [|exact (gp_regionb_stores iw scope Lv Sv entries Rm Dm following _ _ K v I)].
      destruct instruction as [| | v0 x0 idx0| | | | | |c rs ts yes no|lo hi st ind args init rs ts nested| |];
        destruct instruction' as [| | v1 x1 idx1| | | | | |c' rs' ts' yes' no'|lo' hi' st' ind' args' init' rs' ts' nested'| |];
        cbn in I; try contradiction; try discriminate.
      all: first
        [ repeat rewrite andb_true_iff in H; destruct H as [[[_ _] Y] N];
          apply in_app_or in I as [I|I];
            [exact (gp_regionb_stores iw scope Lv Sv entries Rm Dm yes _ _ Y v I)|
             exact (gp_regionb_stores iw scope Lv Sv entries Rm Dm no _ _ N v I)]
        | repeat rewrite andb_true_iff in H; destruct H as [[_ _] Nn];
          exact (gp_regionb_stores iw scope Lv Sv entries Rm Dm nested _ _ Nn v I)
        | apply andb_true_iff in H as [P Ok];
          match type of P with context [certify_scoped_primitive ?s ?r ?i ?j] =>
            destruct (certify_scoped_primitive s r i j) as [[_ R]|]; [|discriminate] end;
          destruct (gp_rename_store _ _ _ _ R) as [x2 [idx2 E]]; try discriminate E;
          injection E as -> _ _; destruct I as [<-|[]]; cbn in Ok; exact Ok
        | apply andb_true_iff in H as [P Ok];
          match type of P with context [certify_scoped_primitive ?s ?r ?i ?j] =>
            destruct (certify_scoped_primitive s r i j) as [[_ R]|]; [|discriminate] end;
          cbn in R; discriminate R ].
Qed.

Lemma gp_memb_in : forall v l, memb v l = true -> In v l.
Proof. intros v l M; unfold memb in M; apply existsb_exists in M as [x [I E]]; apply Nat.eqb_eq in E; subst; exact I. Qed.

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
Local Notation KB := (gpp_KB plan).
Local Notation outs := (gpp_outs plan).
Local Notation bodyB := (gpp_bodyB plan).
Local Notation LB := (gp_seg_bound (3 * sfuel)).
Local Notation idx v := (Some (ScalarBinding (Bits Index v))).
Local Notation env0 thread := (coalesced_entry_environment thread).
Local Notation owns := (gp_kowns plan T galloc goff wgalloc wgoff grid).
Local Notation readonly := (gp_kreadonly plan galloc wgalloc grid).
Local Notation start := (gp_kstart' plan T params rows scfg sctx E0).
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

Lemma gp_pass_T : 0 < T < 2^62.
Proof. destruct (gpf_threads _ _ _ _ _ _ facts) as [[A B] _]; lia. Qed.

Lemma gp_pass_regionB : 0 < D /\
  gr_regionb Index64 (gpp_scope plan) (fun x => x) (gp_lvB plan) (gp_svB plan) (gpp_entriesB plan) [] Rm D
    (gpp_factsB plan) (gkf_body2 F) bodyB = true.
Proof.
  destruct (group_pipeline_check_sound _ _ _ _ _ _ _ check) as [_ [_ [_ [_ [_ [D0 [_ [_ [_ [RB _]]]]]]]]]].
  exact (conj D0 RB).
Qed.

Lemma gp_pass_stores_outs : forall v, In v (gp_store_views bodyB) -> In v outs.
Proof.
  intros v I; apply gp_memb_in; exact (gp_regionb_stores _ _ _ _ _ _ _ _ _ _ (proj2 gp_pass_regionB) v I).
Qed.

(** PlanIterB2.gp_kiterB_inv with the static hypotheses discharged and LB := gl (3*sfuel). *)
Theorem gp_kiterB_pass : forall index thread envP fz, nth_error threads index = Some thread ->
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
  exact (gp_kiterB_inv settings threads memory plan T params rows galloc goff wgalloc wgoff grid zalloc zoff serial_mid
    serial_end Rm sfuel LB scfg sctx E0 (proj1 gp_pass_T) (proj1 gp_pass_regionB) (proj2 gp_pass_regionB)
    (gpf_defsB _ _ _ _ _ _ facts) (gpf_injective _ _ _ _ _ _ facts) (gpf_range _ _ _ _ _ _ facts)
    (gpf_source _ _ _ _ _ _ facts) galloc_inj scope_colB gp_pass_stores_outs
    (fun ctx R env m v m' stp ids lc C Run Seg => gp_seg_len_hyp cfg sfuel ctx R env m v m' stp ids lc C Run Seg)
    th_context th_range th_kernel srcB).
Qed.

(** Pool / ownership facts for Plan.gp_ready_step at ph = 2 (PlanStep2's Section Step2). *)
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
Hypothesis th_phase_env : forall index thread envP, nth_error threads index = Some thread ->
  gp_prefix_env plan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP ->
  envA envP thread (gkf_lo2 F) = idx (KB * col thread) /\ envA envP thread (gkf_hi2 F) = idx (KB * col thread + KB) /\
  envA envP thread (gk_tid N) = idx (thread_lane thread) /\ envA envP thread (gk_cT N) = idx T /\
  envA envP thread (gk_active N) = Some (ScalarBinding (Bits (Integer W1) (flag_value (act thread)))) /\
  envA envP thread (gk_lo2 N) = None /\ envA envP thread (gk_hi2 N) = None /\
  envB (envA envP thread) thread (gkf_i2 F) = None.

(** Plan.gp_ready_step at ph = 2 for [start := gp_kstart'], [ready := gp_kready]. *)
Theorem gp_kready_step2_pass : forall block fz fz' (starts:nat -> thread_control),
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
  exact (gp_kready_step2 settings threads memory plan T params rows galloc goff wgalloc wgoff grid zalloc zoff serial_mid
    serial_end LB scfg sctx E0 width gp_pass_T (proj1 gp_pass_regionB) (gpf_cols _ _ _ _ _ _ facts) loop_ids th_context
    th_range th_block th_cover pool_unique owns_unique th_phase_env gp_kiterB_pass).
Qed.
End Pass.
