(** * PlanThread12's [iterA] for the [loop.map_group_pipeline] kernel (#1639 step 3b, item (2), phase A).
    Thread (block b, lane l), phase A from the block's frozen memory [fz] ([gp_kready] at ph = 1). The invariant is
    the shared [PlanInv.gp_phase_inv memory fz (serial_mid b) T l (gp_wordA ..)]: iteration j (column offset
    o = l + j*T) writes exactly the kept intermediates' words of column [KA*d + o], with the bytes of
    [serial_mid b], and the workgroup duplicates' words [o], with the bytes of the kept intermediate's word
    [goff + base + o] of [serial_mid b]. [gp_kiterA_inv] is [iterA] with the extra premise [gp_src_agree]
    (PlanStart.gp_kstart' carries it). The source side of block b is the hypothesis [srcA] ([gp_srcA]); the kernel
    side is [th_kernelA]. Each iteration is PlanIterA.gp_kiterA_step and gp_kiterA_dup. Mirrors PlanIterB2. *)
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
From Kcert.Forms.loop_map_group_pipeline Require Import Form Total Inject PassCheck SourceBody SourceFrame RunSpec DenseTop
  StoreEvents Create Plan PlanKernel PlanReady PlanInv PlanSrc PlanIterB PlanIterB2 PlanIterA.
Import ListNotations.
Open Scope Z_scope.

(** The phase-A word of block [b] at column offset [o] (STATUS "Phase invariant (phase A/B agents)"). *)
Definition gp_wordA (plan:group_pipeline_plan) (galloc:nat -> nat) (goff:nat -> Z) (wgalloc:Z -> nat -> nat)
    (wgoff:nat -> Z) (b o:Z) (A:nat) (c:Z) (sA:nat) (sc:Z) : Prop :=
  (exists e, In e (gpp_dupsA plan) /\ A = wgalloc b (ge_wview e) /\ c = wgoff (ge_wview e) + o /\
     sA = galloc (ge_view e) /\ sc = goff (ge_view e) + gp_base_of plan b e + o) \/
  (exists v a, In v (gpp_ts plan) /\ A = galloc v /\
     gp_store_affine (gp_col_facts (gpp_F plan)) (gpp_bodyA plan) v = Some a /\ 0 <= o < gpp_KA plan /\
     c = goff v + affine_value a (b / gpp_D plan) (gpp_KA plan * (b mod gpp_D plan) + o) /\ sA = A /\ sc = c).

Section ThreadA.
Variables (settings:interleaving_settings) (threads:list barrier_thread) (memory:byte_memory).
Variables (plan:group_pipeline_plan) (T:Z) (params:list (nat*runtime_type)) (rows:Z).
Variables (galloc:nat -> nat) (goff:nat -> Z) (wgalloc:Z -> nat -> nat) (wgoff:nat -> Z) (grid:Z) (zalloc:nat) (zoff:Z).
Variables serial_mid serial_end:Z -> byte_memory.
Variables (Rm:Z) (sfuel LA:nat) (scfg:byte_memory_config) (sctx:thread_execution_context) (E0:runtime_environment).
Local Notation cfg := (settings_memory settings).
Local Notation F := (gpp_F plan).
Local Notation D := (gpp_D plan).
Local Notation KA := (gpp_KA plan).
Local Notation ts := (gpp_ts plan).
Local Notation dups := (gpp_dupsA plan).
Local Notation bodyA := (gpp_bodyA plan).
Local Notation env0 thread := (coalesced_entry_environment thread).
Local Notation owns := (gp_kowns plan T galloc goff wgalloc wgoff grid).
Local Notation readonly := (gp_kreadonly plan galloc wgalloc grid).
Local Notation ready := (gp_kready plan T rows memory galloc goff wgalloc wgoff grid zalloc zoff serial_mid serial_end).
Local Notation event_ok := (gp_event_ok readonly owns).
Local Notation col thread := (gp_col_of plan (thread_block thread)).
Local Notation row thread := (gp_row_of plan (thread_block thread)).
Local Notation act thread := (gp_active_of plan (thread_block thread) rows).
Local Notation EA envP thread :=
  (gp_envA plan envP (thread_lane thread) (KA * col thread) (KA * col thread + KA) (act thread)).
Local Notation nA thread :=
  (gp_count (KA * col thread + thread_lane thread) (if act thread then KA * col thread + KA else KA * col thread) T).
Local Notation Ls local k := (gp_extend local (gkf_i1 (gpp_F plan)) (ScalarBinding (Bits Index k))).
Local Notation word thread := (gp_wordA plan galloc goff wgalloc wgoff (thread_block thread)).
Local Notation wa thread := (fun g => wgalloc (thread_block thread) (ge_wview g)).
Local Notation wo := (fun g => wgoff (ge_wview g)).

(** The source side of block b's phase A, for a thread's phase start. *)
Definition gp_srcA (thread:barrier_thread) (envP:runtime_environment) (fz:byte_memory) (local Etop:runtime_environment)
    (Reads Wr Dw:nat -> Prop) (sig:nat -> byte_memory) : Prop :=
  let b := thread_block thread in let r := gp_row_of plan b in let d := gp_col_of plan b in
  gp_src_local Index64 scfg sctx plan E0 b local /\ 0 <= r < Rm /\
  (forall v, gp_lvA plan v = true -> gr_in Etop Reads v) /\
  (forall v, gp_svA plan v = true -> gr_in Etop Wr v) /\
  (forall e, In e (gpp_entriesA plan) -> gr_entry_ok Index64 Etop (EA envP thread) Wr r d e) /\
  (forall e, In e dups -> gr_dup_ok Index64 (gp_svA plan) (EA envP thread) Wr r d Dw e) /\
  (forall id, Reads id -> ~ Dw id) /\
  (forall e, In e dups ->
    exists bT dT bW dW, Etop (ge_view e) = Some bT /\ runtime_view_layout bT = Some dT /\ view_strides dT = [1] /\
      ~ Dw (view_allocation dT) /\ EA envP thread (ge_wview e) = Some bW /\ runtime_view_layout bW = Some dW /\
      view_strides dW = [1]) /\
  NoDup (map ge_view dups) /\
  (forall e e' a a', In e dups -> In e' dups -> ge_view e <> ge_view e' ->
    (dup_alloc_T Etop e a -> dup_alloc_T Etop e' a' -> a <> a') /\
    (dup_alloc_W (EA envP thread) e a -> dup_alloc_W (EA envP thread) e' a' -> a <> a')) /\
  (forall v e a b0 dv, gp_svA plan v = true -> gr_dfind dups v = None -> In e dups ->
    Etop v = Some b0 -> runtime_view_layout b0 = Some dv -> dup_alloc_T Etop e a -> view_allocation dv <> a) /\
  (forall v b0 dv, gp_svA plan v = true -> Etop v = Some b0 -> runtime_view_layout b0 = Some dv -> ~ Dw (view_allocation dv)) /\
  (forall e m bT argsT v mT m' t, In e dups -> Etop (ge_view e) = Some bT ->
    eval_runtime_memref_store Index64 cfg (execution_access_context (plan_context settings thread)) m bT argsT v = Returned mT ->
    0 <= t < ge_sz e -> hdr_ok memory m' ->
    exists bW m'', EA envP thread (ge_wview e) = Some bW /\
      eval_runtime_memref_store Index64 cfg (execution_access_context (plan_context settings thread)) m' bW [Bits Index t] v =
        Returned m'') /\
  existing_bindings_preserved Etop local /\ local (gkf_i1 F) = None /\
  (forall k, KA * d <= k < KA * d + KA -> sk_models Index64 Rm D r d (gpp_factsA plan) (Ls local k)) /\
  (forall k, KA * d <= k < KA * d + KA -> affine_environment_models Index64 r k (gp_col_facts F) (Ls local k)) /\
  (forall o, (o < Z.to_nat KA)%nat -> eval_region_in_context sfuel Index64 cfg (plan_context settings thread) YieldExit []
     (gkf_body1 F) (Ls local (KA * d + Z.of_nat o)) (sig o) = Returned ([], sig (S o))) /\
  (forall o m, (o < Z.to_nat KA)%nat -> memory_headers_equal memory m ->
     (forall A off, (forall v, In v ts -> A <> galloc v) -> (forall e, In e dups -> A <> wgalloc b (ge_wview e)) ->
        phase_cell m A off = phase_cell fz A off) ->
     rmem Index64 cfg (plan_context settings thread) (gpp_entriesA plan) Etop (EA envP thread) Reads r d (sig o) m) /\
  (forall m, memory_headers_equal memory m -> dup_readable dups Etop (EA envP thread) m) /\
  (forall o v a i, (o < Z.to_nat KA)%nat -> In v ts -> gp_store_affine (gp_col_facts F) bodyA v = Some a -> 0 <= i < 4 ->
     let c := goff v + affine_value a r (KA * d + Z.of_nat o) in
     phase_cell (serial_mid b) (galloc v) (4 * c + i) = phase_cell (sig (S o)) (galloc v) (4 * c + i) /\
     phase_cell (sig o) (galloc v) (4 * c + i) = phase_cell fz (galloc v) (4 * c + i)) /\
  (forall v, In v ts -> ~ Dw (galloc v)) /\
  (forall e, In e dups -> EA envP thread (ge_view e) = Etop (ge_view e)).

Hypothesis T_range : 0 < T.
Hypothesis D_pos : 0 < D.
Hypothesis H_check : gr_regionb Index64 (gpp_scope plan) (fun x => x) (gp_lvA plan) (gp_svA plan) (gpp_entriesA plan) dups
  Rm D (gpp_factsA plan) (gkf_body1 F) bodyA = true.
Hypothesis H_defs : NoDup (gr_defs bodyA).
Hypothesis H_inj : gp_injectiveb plan = true.
Hypothesis H_range : gp_range_facts plan Rm.
Hypothesis H_source : gp_source_facts plan.
Hypothesis H_create : forall e, In e dups -> gp_createb plan e = true.
Hypothesis H_cr : forall e, In e dups -> 0 <= ge_cr e.
Hypothesis H_cd : forall e, In e dups -> ge_cd e = KA.
Hypothesis galloc_inj : forall v v', In v ts -> In v' ts -> galloc v = galloc v' -> v = v'.
Hypothesis wgalloc_injective : forall b b' w w', 0 <= b < grid -> 0 <= b' < grid -> In w (gp_wviews plan) ->
  In w' (gp_wviews plan) -> wgalloc b w = wgalloc b' w' -> b = b' /\ w = w'.
Hypothesis wgalloc_global : forall b w v, 0 <= b < grid -> In w (gp_wviews plan) -> In v (gp_written plan) ->
  wgalloc b w <> galloc v.
Hypothesis dup_ts : forall e, In e dups -> In (ge_view e) ts.
Hypothesis view_ne : forall e, In e dups -> ge_view e <> ge_wview e.
Hypothesis scope_col : forall id ex, In (id, ex) (gp_col_facts F) -> In id (gpp_scope plan).
Hypothesis stores_ts : forall v, In v (gp_store_views bodyA) -> In v ts \/ exists e, In e dups /\ v = ge_wview e.
Hypothesis seg_len : forall ctx R env m v m' stp ids lc, check_execution_context Index64 ctx = Returned tt ->
  eval_region_in_context (3 * sfuel) Index64 cfg ctx YieldExit [] R env m = Returned (v, m') ->
  segment_run Index64 cfg ctx YieldExit [] R env m stp (RegionEnd YieldExit ids) lc m' -> (length stp <= LA)%nat.
Hypothesis th_context : forall index thread, nth_error threads index = Some thread ->
  check_execution_context Index64 (plan_context settings thread) = Returned tt.
Hypothesis th_range : forall index thread, nth_error threads index = Some thread ->
  0 <= thread_lane thread < T /\ 0 <= thread_block thread < grid.
(** Kernel side of a thread's phase-A environment. *)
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
  exists local Etop Reads Wr Dw sig, gp_srcA thread envP fz local Etop Reads Wr Dw sig.

Lemma gp_wview_dup : forall e, In e dups -> In (ge_wview e) (gp_wviews plan).
Proof. intros e I; right; apply in_map; exact I. Qed.

Lemma gp_ts_written : forall v, In v ts -> In v (gp_written plan).
Proof. intros v I; apply in_or_app; left; exact I. Qed.

Lemma gp_wordA_inj : forall b, 0 <= b < grid ->
  forall o o' A c sA sc sA' sc', gp_wordA plan galloc goff wgalloc wgoff b o A c sA sc ->
    gp_wordA plan galloc goff wgalloc wgoff b o' A c sA' sc' -> o = o'.
Proof.
  intros b Rb o o' A c sA sc sA' sc' W1 W2.
  destruct W1 as [[e [Ie [Ae [Ce _]]]]|[v [a [Iv [Av [Sa [Ro [Ec _]]]]]]]];
  destruct W2 as [[e' [Ie' [Ae' [Ce' _]]]]|[v' [a' [Iv' [Av' [Sa' [Ro' [Ec' _]]]]]]]].
  - destruct (wgalloc_injective b b _ _ Rb Rb (gp_wview_dup e Ie) (gp_wview_dup e' Ie') ltac:(congruence)) as [_ Wv].
    rewrite Wv in Ce; lia.
  - exfalso; exact (wgalloc_global b _ v' Rb (gp_wview_dup e Ie) (gp_ts_written v' Iv') ltac:(congruence)).
  - exfalso; exact (wgalloc_global b _ v Rb (gp_wview_dup e' Ie') (gp_ts_written v Iv) ltac:(congruence)).
  - assert (v' = v) as -> by (apply galloc_inj; [exact Iv'|exact Iv|congruence]).
    rewrite Sa in Sa'; injection Sa' as <-.
    pose proof H_inj as HI; unfold gp_injectiveb in HI; apply andb_true_iff in HI as [HA _]; rewrite forallb_forall in HA.
    pose proof (HA v Iv) as J; unfold gp_injb in J; unfold gp_store_affine in Sa.
    destruct (gp_split_store v bodyA) as [[pre [[x idx] rest]]|]; [|discriminate].
    rewrite Sa in J; repeat rewrite andb_true_iff in J; destruct J as [_ [Col Row]].
    apply Z.eqb_eq in Col; apply Z.leb_le in Row.
    pose proof (Z.mod_pos_bound b D D_pos) as Md.
    pose proof (Z.div_pos b D (proj1 Rb) D_pos) as Dv.
    assert (W : affine_value a (b / D) (KA * (b mod D) + o) = affine_value a (b / D) (KA * (b mod D) + o'))
      by (rewrite Ec in Ec'; apply Z.add_reg_l in Ec'; exact Ec').
    assert (M1 : KA * (b mod D) <= KA * (D - 1)) by (apply Z.mul_le_mono_nonneg_l; lia).
    assert (M0 : 0 <= KA * (b mod D)) by (apply Z.mul_nonneg_nonneg; lia).
    assert (M2 : KA * (D - 1) = KA * D - KA) by ring.
    destruct (gp_inj_value a (KA * D) _ _ (KA * (b mod D) + o) (KA * (b mod D) + o') Col Row Dv Dv
      ltac:(clear - M0 M1 M2 Ro; lia) ltac:(clear - M0 M1 M2 Ro'; lia) W) as [_ E]; apply Z.add_reg_l in E; exact E.
Qed.

Theorem gp_kiterA_inv : forall index thread envP fz, nth_error threads index = Some thread ->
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
  assert (Ro : 0 <= o < KA) by (unfold o; nia).
  set (k := KA * col thread + thread_lane thread + Z.of_nat j * T).
  assert (Ko : k = KA * col thread + o) by (unfold k, o; ring).
  set (o' := Z.to_nat o).
  assert (Oo : Z.of_nat o' = o) by (unfold o'; rewrite Z2Nat.id; lia).
  assert (Lo' : (o' < Z.to_nat KA)%nat) by lia.
  destruct (th_kernelA index thread envP Found Env) as [Ki1 [KEA [Kfree [Kviews [Kts [Kwt Kreads]]]]]].
  destruct (srcA index thread envP fz Found Env Act Ready Headers) as [local [Etop [Reads [Wr [Dw [sig Src]]]]]].
  destruct Src as [Sloc [Rr [RL [RS [RE [RDu [RR [RLy [RDv [RDs [RSs [RD [RDst [Spres [Si1 [Ssk [Saff
    [Sruns [Srmem [Sread [Scells [SDw Ssame]]]]]]]]]]]]]]]]]]]]]].
  assert (agree' : forall id, In id (gpp_scope plan) -> local id <> None -> EA envP thread id = local id).
  { intros id S N; rewrite <- (Agree local Sloc id S N); apply KEA; rewrite (Agree local Sloc id S N); exact N. }
  pose proof (Sruns o' Lo') as Run; rewrite Oo, <- Ko in Run.
  assert (Mem : rmem Index64 cfg (plan_context settings thread) (gpp_entriesA plan) Etop (EA envP thread) Reads
    (row thread) (col thread) (sig o') m).
  { apply (Srmem o' m Lo' (proj1 I)); intros A off NT NW; apply (proj1 (proj2 I)).
    intros o2 c sA sc _ [[e [Ie [Ae _]]]|[v [a [Iv [Av _]]]]].
    - exact (fun _ => NW e Ie Ae).
    - exact (fun _ => NT v Iv Av). }
  assert (Hdr : hdr_ok memory m) by (intros id; destruct I as [H0 _]; pose proof (H0 id); unfold mem_hdr in *; congruence).
  pose proof (gp_views_envA gp_dense_view plan _ (thread_lane thread) (KA * col thread) (KA * col thread + KA) (act thread) Views)
    as DenseA.
  assert (Rk : KA * col thread <= k < KA * col thread + KA) by lia.
  assert (wa_inj : forall e e', In e dups -> In e' dups -> wa thread e = wa thread e' -> ge_wview e = ge_wview e').
  { intros e e' Ie Ie' E; exact (proj2 (wgalloc_injective _ _ _ _ Rb Rb (gp_wview_dup e Ie) (gp_wview_dup e' Ie') E)). }
  assert (wa_global : forall e v, In e dups -> In v ts -> wa thread e <> galloc v).
  { intros e v Ie Iv; exact (wgalloc_global _ _ _ Rb (gp_wview_dup e Ie) (gp_ts_written v Iv)). }
  pose (ctx := plan_context settings thread).
  destruct (gp_kiterA_step cfg ctx (th_context index thread Found) plan Rm galloc goff (row thread) (col thread)
    (wa thread) wo Etop (EA envP thread) local Reads Wr Dw sfuel LA memory H_check H_defs H_inj H_range H_source
    H_create H_cr H_cd Rr Rd galloc_inj wa_inj wa_global dup_ts scope_col RL RS RE RDu RR RLy RDv RDs RSs RD RDst
    Spres Si1 Ki1 agree' Ssk Saff Kfree Kviews stores_ts DenseA Kts Kwt view_ne
    (fun R env m0 v m1 stp ids lc => seg_len _ R env m0 v m1 stp ids lc (th_context index thread Found))
    k (sig o') (sig (S o')) m Rk Run Mem (Sread m (proj1 I)) Hdr) as [m' [stp [lc [Seg [Len [GE [_ [Cls [Mem' Run2]]]]]]]]].
  pose proof (gp_kiterA_dup cfg ctx (th_context index thread Found) plan Rm galloc goff (row thread) (col thread)
    (wa thread) wo Etop (EA envP thread) local Wr Dw sfuel H_inj H_range H_source
    H_create H_cr H_cd Rr Rd galloc_inj wa_inj wa_global dup_ts scope_col RDu
    Ki1 agree' Saff Kviews stores_ts DenseA Kts Kwt Ssame k m m' Rk Run2 (Sread m (proj1 I))) as Dup.
  assert (Wk : forall v a, In v ts -> gp_store_affine (gp_col_facts F) bodyA v = Some a ->
     word thread o (galloc v) (goff v + affine_value a (row thread) k) (galloc v) (goff v + affine_value a (row thread) k)).
  { intros v a Iv Sa; right; exists v, a; split; [exact Iv|split; [reflexivity|split; [exact Sa|split; [exact Ro|]]]].
    split; [|split; reflexivity]; rewrite Ko; reflexivity. }
  assert (Wd0 : forall g, In g dups -> word thread o (wgalloc (thread_block thread) (ge_wview g)) (wgoff (ge_wview g) + o)
     (galloc (ge_view g)) (goff (ge_view g) + gp_base_of plan (thread_block thread) g + o)).
  { intros g Ig; left; exists g; split; [exact Ig|repeat split]. }
  pose proof (gp_wordA_inj (thread_block thread) Rb) as WInj.
  (* the kept intermediates' words hold serial_mid's bytes after the iteration *)
  assert (Tval : forall v a i, In v ts -> gp_store_affine (gp_col_facts F) bodyA v = Some a -> 0 <= i < 4 ->
    phase_cell m' (galloc v) (4 * (goff v + affine_value a (row thread) k) + i) =
    phase_cell (serial_mid (thread_block thread)) (galloc v) (4 * (goff v + affine_value a (row thread) k) + i)).
  { intros v a i Iv Sa Ri.
    destruct (Scells o' v a i Lo' Iv Sa Ri) as [Ca Cb]; cbv zeta in Ca, Cb; rewrite Oo, <- Ko in Ca, Cb.
    destruct GE as [_ [_ [_ G4]]].
    destruct (G4 (galloc v) (4 * (goff v + affine_value a (row thread) k) + i) (SDw v Iv)) as [[S1 S2]|S3].
    - rewrite (gp_loc_cell _ _ _ _ S2), Ca, (gp_loc_cell _ _ _ _ S1), Cb.
      apply (proj1 (proj2 I)); intros o2 c2 sA2 sc2 Dn W2 Rng.
      pose proof (gp_cell_word _ c2 i Ri Rng) as ->.
      pose proof (WInj _ _ _ _ _ _ _ _ W2 (Wk v a Iv Sa)) as ->.
      destruct Dn as [[_ Lt] _]; unfold o in Lt; lia.
    - rewrite <- (gp_loc_cell _ _ _ _ S3); symmetry; exact Ca. }
  exists m', stp, lc; split; [exact Seg|split; [split; [|exact Len]|]].
  - intros e Ie; unfold gp_event_ok.
    destruct (Cls e Ie) as [[Mr [v [b0 [dv [E [i [Iv [B0 [L0 [De [Al [Wd [Ri Off]]]]]]]]]]]]]|
                            [[Mw [v [a [Iv [Sa [Al [Wd Off]]]]]]]|[Mw [g [Ig [Al [Wd Off]]]]]]].
    + destruct (Kreads v b0 dv E i Iv B0 L0 De Ri) as [Ro0|[l' [p [Lp Ow]]]].
      * left; split; [exact Mr|rewrite Al; exact Ro0].
      * right; exists (view_offset dv + i); split; [exact Wd|split; [exact Off|right; split; [exact Mr|]]].
        exists l', p; split; [exact Lp|rewrite Al; exact Ow].
    + right; exists (goff v + affine_value a (row thread) k).
      split; [exact Wd|split; [exact Off|left; split; [exact Mw|]]].
      rewrite Al; split; [exact Rb|split; [exact Rl|right; right; left; split; [reflexivity|]]].
      exists v, a, o; split; [exact Iv|split; [reflexivity|split; [exact Sa|split; [exact Ro|split]]]].
      * unfold o; rewrite Z.mod_add by lia; apply Z.mod_small; exact Rl.
      * rewrite Ko; reflexivity.
    + right; exists (wgoff (ge_wview g) + o).
      split; [exact Wd|split; [rewrite Off; f_equal; f_equal; lia|left; split; [exact Mw|]]].
      rewrite Al; split; [exact Rb|split; [exact Rl|right; left; split; [reflexivity|]]].
      exists g; split; [exact Ig|split; [reflexivity|]].
      exists o; split; [lia|split; [|reflexivity]].
      unfold o; rewrite Z.mod_add by lia; apply Z.mod_small; exact Rl.
  - apply (gp_phase_inv_step memory fz (serial_mid (thread_block thread)) T (thread_lane thread) (word thread) WInj j m m'
      T_range Rl I).
    + intros id; destruct I as [H0 _]; destruct GE as [_ [G2 _]]; pose proof (H0 id); pose proof (G2 id).
      unfold mem_hdr in *; congruence.
    + intros A off Nw; rewrite Mem'; apply apply_writes_untouched.
      destruct (gp_cell_writes_cases A off (run_events stp)) as [Nil|[e [Ie W]]]; [exact Nil|exfalso].
      pose proof (Seg FinishThread) as R1.
      destruct (Cls e Ie) as [[Mr [v [b0 [dv [E [i [Iv [B0 [L0 [De [Al [Wd [Ri Off]]]]]]]]]]]]]|
                              [[Mw [v [a [Iv [Sa [Al [Wd Off]]]]]]]|[Mw [g [Ig [Al [Wd Off]]]]]]].
      * destruct (gp_write_event_word Index64 cfg _ _ _ _ _ _ e A off R1 Ie W Wd) as [Mw' _]; congruence.
      * destruct (gp_write_event_word Index64 cfg _ _ _ _ _ _ e A off R1 Ie W Wd) as [_ [Ae Cov]].
        rewrite Al in Ae; subst A.
        apply (Nw _ _ _ (Wk v a Iv Sa)); lia.
      * destruct (gp_write_event_word Index64 cfg _ _ _ _ _ _ e A off R1 Ie W Wd) as [_ [Ae Cov]].
        rewrite Al in Ae; subst A.
        apply (Nw _ _ _ (Wd0 g Ig)); rewrite Off in Cov; lia.
    + intros A c sA sc i Wd Ri; change (thread_lane thread + Z.of_nat j * T) with o in Wd.
      destruct Wd as [[g [Ig [-> [-> [-> ->]]]]]|[v [a [Iv [Av [Sa [_ [Ec [-> ->]]]]]]]]].
      * (* the duplicate's word: the kept intermediate's word of the same column *)
        pose proof (Dup g (Z.to_nat i) Ig ltac:(lia)) as Dg; cbv beta in Dg.
        rewrite Z2Nat.id in Dg by lia.
        assert (Kd : k - KA * col thread = o) by lia.
        rewrite Kd in Dg; rewrite Dg.
        pose proof (dup_ts g Ig) as IT.
        pose proof H_inj as HI; unfold gp_injectiveb in HI; apply andb_true_iff in HI as [HA _]; rewrite forallb_forall in HA.
        destruct (gp_injb_split _ _ _ _ (HA _ IT)) as [pre [x [idx [rest [a0 [Sp _]]]]]].
        destruct (gpa_create_split plan g pre x idx rest Sp (H_create g Ig)) as [t [rest' [_ [_ [_ Aff]]]]].
        assert (SaT : gp_store_affine (gp_col_facts F) bodyA (ge_view g) =
          Some {| affine_row := ge_cr g; affine_column := 1; affine_constant := 0 |})
          by (unfold gp_store_affine; rewrite Sp; exact Aff).
        pose proof (Tval _ _ i IT SaT Ri) as Tv.
        unfold affine_value in Tv; cbn [affine_row affine_column affine_constant] in Tv.
        assert (Eb : goff (ge_view g) + gp_base_of plan (thread_block thread) g + o = goff (ge_view g) + (ge_cr g * row thread + k)).
        { unfold gp_base_of; rewrite (H_cd g Ig); fold (row thread); fold (col thread); lia. }
        rewrite Eb.
        replace (goff (ge_view g) + (ge_cr g * row thread + k)) with (goff (ge_view g) + (ge_cr g * row thread + 1 * k + 0)) by ring.
        exact Tv.
      * subst A c.
        assert (Ek' : KA * (thread_block thread mod D) + o = k) by (rewrite Ko; reflexivity).
        rewrite Ek'; exact (Tval v a i Iv Sa Ri).
Qed.
End ThreadA.
