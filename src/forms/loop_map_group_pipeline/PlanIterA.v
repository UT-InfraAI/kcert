(** * One phase-A iteration of a [loop.map_group_pipeline] kernel thread (#1639 step 3b, item (2), phase A).
    Column [k] of the group (row [r], column block [d]): the source runs its phase-A body [gkf_body1] at
    [i1 = k] in the environment [Ls k] (the source's column environment [local], StageChain.gp_group_run)
    from the serial memory [sig] to [sig']; the kernel runs the redirected body [gpp_bodyA] at [i1 = k] in its
    phase-A top environment [EA] ([Ek k]) from [m]. From GroupRedirect.gr_region_forward / gr_region_effect
    (with the duplicated stores of the kept intermediates), Events.region_segment,
    StoreEvents.store_split_events (with PlanSegDet.gp_segment_det), DenseTop.gp_event_word_top, the exact store
    index of the kept intermediates (PassCheck gpf_range / gpf_source, Inject gp_injb) and the creation shape of
    the duplicated stores (Create.gp_createb: [T[idx] := x; t := idx - base; WT[t] := x]):
    [gp_kiterA_step] gives the kernel's segment, its length bound, the group effect against the source, the
    duplicate pairing ([dup_pairs]) and the class of every event: a read of a dense load view of the body, a
    4-byte write of kept intermediate [v] at word [goff v + affine_value a r k], or a 4-byte write of the
    workgroup duplicate of entry [e] at word [wo e + (k - KA*d)]. Mirrors PlanIterB.gp_kiter_step. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
  RuntimeMemory StructuredIR.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep AccessEvents Trace FixedViews.
From Kcert.Analyses.memory Require Import IndexProvenance.
From Kcert.Analyses.execution Require Import IterationFootprints ScopedStructuredRenaming RegionComparison.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.samefusion Require Import SameIndexForm SameGroupEffect SameGroupRegion SameGroupSlice SameGroupKeepForm.
From Kcert.Analyses.groupmap Require Import GroupRedirect.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun WordCells.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Total Create Events StoreEvents Inject PassCheck SourceBody
  SourceFrame RunSpec DenseTop PlanKernel PlanSegDet PlanLoadCells PlanCreateValue.
Import ListNotations.
Open Scope Z_scope.

Lemma gpa_extend_fresh_preserves : forall env x v, env x = None -> existing_bindings_preserved env (gp_extend env x v).
Proof.
  intros env x v N id w B; unfold gp_extend; destruct (Nat.eqb id x) eqn:E; [apply Nat.eqb_eq in E; subst; congruence|exact B].
Qed.

Lemma gpa_extend_view : forall env x s id b d, gp_extend env x (ScalarBinding s) id = Some b ->
  runtime_view_layout b = Some d -> env id = Some b.
Proof.
  intros env x s id b d B L; unfold gp_extend in B; destruct (Nat.eqb id x); [injection B as <-; discriminate|exact B].
Qed.

Lemma gpa_lookup_nil : forall env ids, lookup_bindings env ids = Returned [] -> ids = [].
Proof.
  intros env [|x ids] L; [reflexivity|exfalso]; cbn [lookup_bindings] in L.
  destruct (env x); [|discriminate]; destruct (lookup_bindings env ids); cbn [bind_execution] in L; discriminate.
Qed.

Lemma gpa_prepend_app : forall p1 p2 R, gp_prepend (p1 ++ p2) R = gp_prepend p1 (gp_prepend p2 R).
Proof. intros p1 p2 R; unfold gp_prepend; rewrite fold_right_app; reflexivity. Qed.

Lemma gpa_prefix_app : forall p1 p2 fuel iw cfg ctx env m rem L m',
  eval_instruction_prefix fuel iw cfg ctx (p1 ++ p2) env m = Returned (rem, (L, m')) ->
  exists f0 L0 m0, eval_instruction_prefix fuel iw cfg ctx p1 env m = Returned (f0, (L0, m0)) /\
    eval_instruction_prefix f0 iw cfg ctx p2 L0 m0 = Returned (rem, (L, m')).
Proof.
  induction p1 as [|i p1 IH]; intros p2 fuel iw cfg ctx env m rem L m' E.
  - exists fuel, env, m; split; [reflexivity|exact E].
  - cbn [app eval_instruction_prefix] in E |- *.
    destruct (check_execution_context iw ctx) as [[]|x| |x|x]; cbn [bind_execution] in E |- *; try discriminate.
    destruct fuel as [|f]; [discriminate|].
    destruct (eval_instruction_in_context iw cfg ctx f (eval_region_in_context f iw cfg ctx) i env m) as [[L1 m1]|x| |x|x];
      cbn [bind_execution] in E |- *; try discriminate.
    exact (IH _ _ _ _ _ _ _ _ _ _ E).
Qed.

(** The duplicated store's creation shape at the kept intermediate's split. *)
Lemma gpa_create_split : forall plan e pre x idx rest,
  gp_split_store (ge_view e) (gpp_bodyA plan) = Some (pre, (x, idx, rest)) -> gp_createb plan e = true ->
  exists t rest', rest = RegionDo (ScalarInstruction t gr_sub_op [idx; ge_base e])
      (RegionDo (StoreInstruction (ge_wview e) x [t]) rest') /\
    ~ In (ge_wview e) (gp_store_views (gp_prepend pre (RegionEnd YieldExit []))) /\
    ~ In (ge_wview e) (gp_store_views rest') /\
    affine_lookup (affine_prefix_facts (gp_col_facts (gpp_F plan)) pre) idx =
      Some {| affine_row := ge_cr e; affine_column := 1; affine_constant := 0 |}.
Proof.
  intros plan e pre x idx rest0 Sp C; unfold gp_createb in C; rewrite Sp in C.
  destruct rest0 as [|[t op [|a [|b [|? ?]]]| | | | | | | | | | |] [|[|? ? ?|w x' [|t' [|? ?]]| | | | | | | | |] rest]];
    try discriminate.
  repeat rewrite andb_true_iff in C.
  destruct C as [[[[[[[[[[Eop Ea] Eb] Ew] Ex] Et] NT] NW] NTp] NWp] Aff].
  apply scalar_operation_eqb_spec in Eop; apply Nat.eqb_eq in Ea, Eb, Ew, Ex, Et; subst op a b w x' t'.
  apply negb_true_iff in NW, NWp.
  exists t, rest; split; [reflexivity|].
  split; [intro I; apply memb_complete in I; congruence|].
  split; [intro I; apply memb_complete in I; congruence|].
  destruct (affine_lookup _ idx) as [[ar ac ak]|]; [|discriminate].
  cbn in Aff; repeat rewrite andb_true_iff in Aff; destruct Aff as [[Er Ec] Ek].
  apply Z.eqb_eq in Er, Ec, Ek; subst; reflexivity.
Qed.

Section KIterA.
Variables (cfg:byte_memory_config) (ctx:thread_execution_context).
Hypothesis Ctx : check_execution_context Index64 ctx = Returned tt.
Variables (plan:group_pipeline_plan) (Rm:Z) (galloc:nat -> nat) (goff:nat -> Z) (r d:Z).
Variables (wa:gr_entry -> nat) (wo:gr_entry -> Z).          (* allocation / element offset of a duplicate's WT *)
Variables (Etop EA local:runtime_environment) (Reads Wr Dw:nat -> Prop) (sfuel LA:nat) (Mh:byte_memory).
Local Notation F := (gpp_F plan).
Local Notation D := (gpp_D plan).
Local Notation KA := (gpp_KA plan).
Local Notation ts := (gpp_ts plan).
Local Notation dups := (gpp_dupsA plan).
Local Notation bodyA := (gpp_bodyA plan).
Local Notation Ek k := (gp_extend EA (gkf_i1 (gpp_F plan)) (ScalarBinding (Bits Index k))).
Local Notation Ls k := (gp_extend local (gkf_i1 (gpp_F plan)) (ScalarBinding (Bits Index k))).

(** Static facts of the plan (Form check, PassCheck). *)
Hypothesis H_check : gr_regionb Index64 (gpp_scope plan) (fun x => x) (gp_lvA plan) (gp_svA plan) (gpp_entriesA plan) dups
  Rm D (gpp_factsA plan) (gkf_body1 F) bodyA = true.
Hypothesis H_defs : NoDup (gr_defs bodyA).
Hypothesis H_inj : gp_injectiveb plan = true.
Hypothesis H_range : gp_range_facts plan Rm.
Hypothesis H_source : gp_source_facts plan.
Hypothesis H_create : forall e, In e dups -> gp_createb plan e = true.
Hypothesis H_cr : forall e, In e dups -> 0 <= ge_cr e.
Hypothesis H_cd : forall e, In e dups -> ge_cd e = KA.
Hypothesis H_r : 0 <= r < Rm.
Hypothesis H_d : 0 <= d < D.
Hypothesis galloc_inj : forall v v', In v ts -> In v' ts -> galloc v = galloc v' -> v = v'.
Hypothesis wa_inj : forall e e', In e dups -> In e' dups -> wa e = wa e' -> ge_wview e = ge_wview e'.
Hypothesis wa_global : forall e v, In e dups -> In v ts -> wa e <> galloc v.
Hypothesis dup_ts : forall e, In e dups -> In (ge_view e) ts.
Hypothesis scope_col : forall id ex, In (id, ex) (gp_col_facts F) -> In id (gpp_scope plan).
(** GroupRedirect's section facts for phase A. *)
Hypothesis R_load : forall v, gp_lvA plan v = true -> gr_in Etop Reads v.
Hypothesis R_store : forall v, gp_svA plan v = true -> gr_in Etop Wr v.
Hypothesis R_entries : forall e, In e (gpp_entriesA plan) -> gr_entry_ok Index64 Etop EA Wr r d e.
Hypothesis R_dups : forall e, In e dups -> gr_dup_ok Index64 (gp_svA plan) EA Wr r d Dw e.
Hypothesis R_reads : forall id, Reads id -> ~ Dw id.
Hypothesis R_layouts : forall e, In e dups ->
  exists bT dT bW dW, Etop (ge_view e) = Some bT /\ runtime_view_layout bT = Some dT /\ view_strides dT = [1] /\
    ~ Dw (view_allocation dT) /\ EA (ge_wview e) = Some bW /\ runtime_view_layout bW = Some dW /\ view_strides dW = [1].
Hypothesis R_dupviews : NoDup (map ge_view dups).
Hypothesis R_dupsep : forall e e' a a', In e dups -> In e' dups -> ge_view e <> ge_view e' ->
  (dup_alloc_T Etop e a -> dup_alloc_T Etop e' a' -> a <> a') /\ (dup_alloc_W EA e a -> dup_alloc_W EA e' a' -> a <> a').
Hypothesis R_storesep : forall v e a b dv, gp_svA plan v = true -> gr_dfind dups v = None -> In e dups ->
  Etop v = Some b -> runtime_view_layout b = Some dv -> dup_alloc_T Etop e a -> view_allocation dv <> a.
Hypothesis R_storeDw : forall v b dv, gp_svA plan v = true -> Etop v = Some b -> runtime_view_layout b = Some dv ->
  ~ Dw (view_allocation dv).
Hypothesis R_dupstore : forall e m bT argsT v mT m' t, In e dups -> Etop (ge_view e) = Some bT ->
  eval_runtime_memref_store Index64 cfg (execution_access_context ctx) m bT argsT v = Returned mT ->
  0 <= t < ge_sz e -> hdr_ok Mh m' ->
  exists bW m'', EA (ge_wview e) = Some bW /\
    eval_runtime_memref_store Index64 cfg (execution_access_context ctx) m' bW [Bits Index t] v = Returned m''.
(** Environments: the source column environment and the kernel phase-A top environment. *)
Hypothesis src_pres : existing_bindings_preserved Etop local.
Hypothesis src_i1 : local (gkf_i1 F) = None.
Hypothesis ker_i1 : EA (gkf_i1 F) = None.
Hypothesis agree : forall id, In id (gpp_scope plan) -> local id <> None -> EA id = local id.
Hypothesis src_sk : forall k, KA * d <= k < KA * d + KA -> sk_models Index64 Rm D r d (gpp_factsA plan) (Ls k).
Hypothesis src_aff : forall k, KA * d <= k < KA * d + KA -> affine_environment_models Index64 r k (gp_col_facts F) (Ls k).
Hypothesis dfree : forall k, gr_dfree (Ek k) bodyA.
Hypothesis views : forall v, In v (gp_load_views bodyA) \/ In v (gp_store_views bodyA) ->
  exists b dv, EA v = Some b /\ runtime_view_layout b = Some dv.
Hypothesis stores_ts : forall v, In v (gp_store_views bodyA) -> In v ts \/ exists e, In e dups /\ v = ge_wview e.
Hypothesis dense : environment_views gp_dense_view EA.
Hypothesis ts_link : forall v, In v ts -> exists b dv, EA v = Some b /\ runtime_view_layout b = Some dv /\
  view_allocation dv = galloc v /\ view_offset dv = goff v.
Hypothesis wt_link : forall e, In e dups -> exists b dv, EA (ge_wview e) = Some b /\ runtime_view_layout b = Some dv /\
  view_allocation dv = wa e /\ view_offset dv = wo e.
Hypothesis view_ne : forall e, In e dups -> ge_view e <> ge_wview e.
Hypothesis dup_same : forall e, In e dups -> EA (ge_view e) = Etop (ge_view e).
(** Step bound of a kernel body segment from its fuel (PlanSegLen). *)
Hypothesis seg_len : forall R env m v m' stp ids lc,
  eval_region_in_context (3 * sfuel) Index64 cfg ctx YieldExit [] R env m = Returned (v, m') ->
  segment_run Index64 cfg ctx YieldExit [] R env m stp (RegionEnd YieldExit ids) lc m' -> (length stp <= LA)%nat.

(** The class of a phase-A iteration event at column [k]. *)
Definition gp_keventA_class (k:Z) (e:byte_access_event) : Prop :=
  (event_mode e = ReadAccess /\ exists v b dv E i, In v (gp_load_views bodyA) /\ EA v = Some b /\
     runtime_view_layout b = Some dv /\ gp_dense32 dv E /\ event_allocation e = view_allocation dv /\
     event_width e = Store32 /\ 0 <= i < E /\ event_offset e = 4 * (view_offset dv + i)) \/
  (event_mode e = WriteAccess /\ exists v a, In v ts /\ gp_store_affine (gp_col_facts F) bodyA v = Some a /\
     event_allocation e = galloc v /\ event_width e = Store32 /\ event_offset e = 4 * (goff v + affine_value a r k)) \/
  (event_mode e = WriteAccess /\ exists g, In g dups /\ event_allocation e = wa g /\ event_width e = Store32 /\
     event_offset e = 4 * (wo g + (k - KA * d))).

Lemma gpa_modulus64 : scalar_modulus Index64 Index = 2^64.
Proof. reflexivity. Qed.

(** The two stores of a kept intermediate [v]: the global index, and (for a duplicated one) the offset store. *)
Lemma gpa_ts_index : forall k v pre x idx rest, KA * d <= k < KA * d + KA -> In v ts ->
  gp_split_store v bodyA = Some (pre, (x, idx, rest)) ->
  forall fuel m rem L1 m1, eval_instruction_prefix fuel Index64 cfg ctx pre (Ek k) m = Returned (rem, (L1, m1)) ->
  exists a, gp_store_affine (gp_col_facts F) bodyA v = Some a /\ affine_lookup (affine_prefix_facts (gp_col_facts F) pre) idx = Some a /\
    0 <= affine_value a r k < 2^63 /\ L1 idx = Some (ScalarBinding (Bits Index (affine_value a r k))).
Proof.
  intros k v pre x idx rest Rk Iv Sp fuel m rem L1 m1 Pre.
  pose proof H_inj as HI; unfold gp_injectiveb in HI; apply andb_true_iff in HI as [HA _]; rewrite forallb_forall in HA.
  pose proof (HA v Iv) as Hv.
  destruct (gp_injb_split _ _ _ _ Hv) as [pre' [x' [idx' [rest' [a [Sp' [_ [_ La]]]]]]]].
  rewrite Sp in Sp'; injection Sp' as <- <- <- <-.
  assert (AffK : affine_environment_models Index64 r k (gp_col_facts F) (Ek k)).
  { intros id ex Iin; pose proof (src_aff k Rk id ex Iin) as Hs.
    assert (Agree : forall id, In id (gpp_scope plan) -> Ls k id <> None -> Ek k id = Ls k id).
    { intros id0 S N; unfold gp_extend in *; destruct (Nat.eqb id0 (gkf_i1 F)); [reflexivity|apply agree; assumption]. }
    rewrite (Agree id (scope_col id ex Iin) ltac:(rewrite Hs; discriminate)); exact Hs. }
  destruct (affine_any_facts_sound pre fuel Index64 cfg ctx r k (gp_col_facts F) (Ek k) m rem L1 m1 AffK Pre) as [ML _].
  assert (AffA : gp_affine_of (gp_col_facts F) bodyA v = Some a) by (unfold gp_affine_of; rewrite Sp; exact La).
  destruct H_range as [HRA _]; destruct (HRA v Iv) as [a' [Ea' Ra']].
  destruct H_source as [HSA _]; destruct (HSA v Iv) as [Eq _].
  rewrite Eq, AffA in Ea'; injection Ea' as <-.
  pose proof (gp_injb_column _ _ _ _ _ Hv AffA) as Col.
  assert (Hk : 0 <= k < KA * D) by (clear - Rk H_d; nia).
  pose proof (gp_range_value Rm (KA * D) a r k Ra' Col H_r Hk) as Rg.
  pose proof (affine_fact_exact_index _ _ _ _ _ _ _ ML La ltac:(rewrite gpa_modulus64; lia)) as Ei.
  exists a; split; [unfold gp_store_affine; rewrite Sp; exact La|split; [exact La|split; [exact Rg|exact Ei]]].
Qed.

Theorem gp_kiterA_step : forall k sig sig' m, KA * d <= k < KA * d + KA ->
  eval_region_in_context sfuel Index64 cfg ctx YieldExit [] (gkf_body1 F) (Ls k) sig = Returned ([], sig') ->
  rmem Index64 cfg ctx (gpp_entriesA plan) Etop EA Reads r d sig m -> dup_readable dups Etop EA m -> hdr_ok Mh m ->
  exists m' stp lc, segment_run Index64 cfg ctx YieldExit [] bodyA (Ek k) m stp (RegionEnd YieldExit []) lc m' /\
    (length stp <= LA)%nat /\ group_effect Dw Wr sig sig' m m' /\ dup_pairs Index64 cfg ctx dups Etop EA r d m m' /\
    (forall e, In e (run_events stp) -> gp_keventA_class k e) /\ m' = apply_writes m (run_events stp) /\
    eval_region_in_context (3 * sfuel) Index64 cfg ctx YieldExit [] bodyA (Ek k) m = Returned ([], m').
Proof.
  intros k sig sig' m Rk Run1 Mem Readable Hdr.
  assert (Rr : 0 <= r <= Rm) by lia.
  assert (Rd : 0 <= d <= D) by lia.
  assert (Inj : scoped_renaming_injective (fun x => In x (gpp_scope plan)) (fun x => x)) by (intros a b _ _ E; exact E).
  assert (Ext1 : existing_bindings_preserved Etop (Ls k))
    by (intros id v B; exact (gpa_extend_fresh_preserves local _ _ src_i1 id v (src_pres id v B))).
  pose proof (gpa_extend_fresh_preserves EA _ (ScalarBinding (Bits Index k)) ker_i1) as Ext2.
  assert (Agree : gf_env (fun x => In x (gpp_scope plan)) (fun x => x) (Ls k) (Ek k)).
  { intros id S N; cbv beta; unfold gp_extend in *; destruct (Nat.eqb id (gkf_i1 F)); [reflexivity|apply agree; assumption]. }
  destruct (gr_region_forward Index64 cfg ctx Ctx (gpp_scope plan) (fun x => x) (gp_lvA plan) (gp_svA plan)
    (gpp_entriesA plan) dups Rm D Etop EA Reads Wr r d Dw Inj R_load R_store R_entries R_dups R_reads Rr Rd
    R_layouts R_dupviews R_dupsep R_storesep R_storeDw Mh R_dupstore sfuel (3 * sfuel) (gpp_factsA plan) (gkf_body1 F) bodyA
    (Ls k) (Ek k) sig m [] sig' YieldExit [] ltac:(lia) H_check H_defs (dfree k) Ext1 Ext2 Agree (src_sk k Rk) Mem Readable
    Hdr Run1) as [m' Run2].
  destruct (gr_region_effect Index64 cfg ctx Ctx (gpp_scope plan) (fun x => x) (gp_lvA plan) (gp_svA plan)
    (gpp_entriesA plan) dups Rm D Etop EA Reads Wr r d Dw Inj R_load R_store R_entries R_dups R_reads Rr Rd
    R_layouts R_dupviews R_dupsep R_storesep R_storeDw sfuel (3 * sfuel) (gpp_factsA plan) (gkf_body1 F) bodyA
    (Ls k) (Ek k) sig m [] sig' [] m' YieldExit [] H_check Ext1 Ext2 Agree (src_sk k Rk) Mem Readable Run1 Run2)
    as [_ [GE DP]].
  set (LV := fun v => In v (gp_load_views bodyA)).
  set (SV := fun v => In v ts \/ exists e, In e dups /\ v = ge_wview e).
  assert (Bound : forall v, In v (gp_load_views bodyA) \/ In v (gp_store_views bodyA) -> view_bound (Ek k) v).
  { intros v I; destruct (views v I) as [b [dv [B L]]]; exists b, dv; split; [|exact L].
    unfold gp_extend; destruct (Nat.eqb v (gkf_i1 F)) eqn:E; [apply Nat.eqb_eq in E; subst; congruence|exact B]. }
  assert (Views : views_ok (Ek k) LV SV bodyA).
  { split; intros v I; split.
    - exact I.
    - exact (Bound v (or_introl I)).
    - exact (stores_ts v I).
    - exact (Bound v (or_intror I)). }
  destruct (region_segment Index64 cfg ctx (Ek k) LV SV Ctx (3 * sfuel) YieldExit [] bodyA (Ek k) m [] m' Views
    (fun id v B => B) Run2) as [stp [ids [lc [Seg [Look [_ Ok]]]]]].
  rewrite (gpa_lookup_nil _ _ Look) in Seg.
  exists m', stp, lc; split; [exact Seg|split; [exact (seg_len _ _ _ _ _ _ _ _ Run2 Seg)|split; [exact GE|split; [exact DP|split]]]].
  2: split; [exact (phase_run_memory _ _ _ _ _ _ _ _ (Seg FinishThread))|exact Run2].
  intros e I.
  pose proof (gp_views_extend gp_dense_view EA (gkf_i1 F) (Bits Index k) dense) as DenseK.
  destruct (gp_event_word_top Index64 (Ek k) LV SV e (Ok e I) DenseK)
    as [v [bv [dv [E [i [Tv [Lv [De [Al [Md [Wd [Ri Off]]]]]]]]]]]].
  pose proof (gpa_extend_view _ _ _ _ _ _ Tv Lv) as EAv.
  (* the allocation of a stored view: a kept intermediate's or a duplicate's *)
  assert (SVall : forall w bw dw, SV w -> Ek k w = Some bw -> runtime_view_layout bw = Some dw ->
    (exists u, In u ts /\ w = u /\ view_allocation dw = galloc u) \/
    (exists g, In g dups /\ w = ge_wview g /\ view_allocation dw = wa g)).
  { intros w bw dw [Iw|[g [Ig ->]]] Tw Lw; pose proof (gpa_extend_view _ _ _ _ _ _ Tw Lw) as EAw.
    - left; exists w; split; [exact Iw|split; [reflexivity|]].
      destruct (ts_link w Iw) as [b0 [d0 [B0 [L0 [A0 _]]]]].
      rewrite EAw in B0; injection B0 as <-; rewrite Lw in L0; injection L0 as <-; exact A0.
    - right; exists g; split; [exact Ig|split; [reflexivity|]].
      destruct (wt_link g Ig) as [b0 [d0 [B0 [L0 [A0 _]]]]].
      rewrite EAw in B0; injection B0 as <-; rewrite Lw in L0; injection L0 as <-; exact A0. }
  assert (SameAlloc : forall w w' bw dw bw' dw', SV w -> SV w' -> Ek k w = Some bw -> runtime_view_layout bw = Some dw ->
    Ek k w' = Some bw' -> runtime_view_layout bw' = Some dw' -> view_allocation dw = view_allocation dw' -> w = w').
  { intros w w' bw dw bw' dw' Sw Sw' Tw Lw Tw' Lw' Al'.
    destruct (SVall w bw dw Sw Tw Lw) as [[u [Iu [-> Au]]]|[g [Ig [-> Ag]]]];
    destruct (SVall w' bw' dw' Sw' Tw' Lw') as [[u' [Iu' [-> Au']]]|[g' [Ig' [-> Ag']]]].
    - apply galloc_inj; [exact Iu|exact Iu'|congruence].
    - exfalso; exact (wa_global g' u Ig' Iu ltac:(congruence)).
    - exfalso; exact (wa_global g u' Ig Iu' ltac:(congruence)).
    - apply wa_inj; [exact Ig|exact Ig'|congruence]. }
  destruct Md as [[Mr LVv]|[Mw SVv]].
  - left; split; [exact Mr|exists v, bv, dv, E, i; split; [exact LVv|split; [exact EAv|split; [exact Lv|split; [exact De|split; [exact Al|split; [exact Wd|split; [exact Ri|exact Off]]]]]]]].
  - right.
    assert (Other : forall pre w x idx rest, views_ok (Ek k) LV SV (gp_prepend pre (RegionDo (StoreInstruction w x [idx]) rest)) ->
      bodyA = gp_prepend pre (RegionDo (StoreInstruction w x [idx]) rest) -> SV w -> v = w ->
      ~ In w (gp_store_views (gp_prepend pre (RegionEnd YieldExit []))) -> ~ In w (gp_store_views rest) ->
      exists L1 rem m1 args, eval_instruction_prefix (3 * sfuel) Index64 cfg ctx pre (Ek k) m = Returned (rem, (L1, m1)) /\
        lookup_scalars L1 [idx] = Returned args /\ exact_store_event Index64 (Ek k) w args e).
    { intros pre w x idx rest Vw Shape Sw Ew Npre Nrest; subst w.
      pose proof Run2 as Run2'; rewrite Shape in Run2'.
      destruct (store_split_events Index64 cfg ctx Ctx (Ek k) LV SV pre v x idx rest (3 * sfuel) YieldExit [] (Ek k) m [] m'
        Vw Npre Nrest (fun id w B => B) Run2') as [st2 [ids2 [bl2 [rem [L1 [m1 [args [Seg2 [_ [_ [Pre [Args Cls]]]]]]]]]]]].
      rewrite <- Shape in Seg2.
      destruct (gp_segment_det _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seg Seg2) as [<- _].
      exists L1, rem, m1, args; split; [exact Pre|split; [exact Args|]].
      destruct (Cls e I) as [Ok2|Exact]; [exfalso|exact Exact].
      destruct Ok2 as [w2 [b2 [d2 [T2 [L2 [Al2 [Md2 _]]]]]]].
      destruct Md2 as [[Mr _]|[_ [SV2 Ne]]]; [congruence|].
      apply Ne; symmetry; exact (SameAlloc v w2 bv dv b2 d2 SVv SV2 Tv Lv T2 L2 ltac:(congruence)). }
    destruct SVv as [Iv|[g [Ig ->]]].
    + (* a kept intermediate's global store *)
      left; split; [exact Mw|].
      pose proof H_inj as HI; unfold gp_injectiveb in HI; apply andb_true_iff in HI as [HA _]; rewrite forallb_forall in HA.
      destruct (gp_injb_split _ _ _ _ (HA v Iv)) as [pre [x [idx [rest [a0 [Sp [Npre [Nrest _]]]]]]]].
      pose proof (gp_split_store_sound _ _ _ _ _ _ Sp) as Shape.
      pose proof Views as Views'; rewrite Shape in Views'.
      destruct (Other pre v x idx rest Views' Shape (or_introl Iv) eq_refl Npre Nrest) as [L1 [rem [m1 [args [Pre [Args Exact]]]]]].
      destruct (gpa_ts_index k v pre x idx rest Rk Iv Sp _ _ _ _ _ Pre) as [a [Sa [_ [_ Ei]]]].
      cbn [lookup_scalars] in Args; unfold lookup_scalar in Args; rewrite Ei in Args; cbn [bind_execution] in Args.
      injection Args as Ha.
      destruct (ts_link v Iv) as [b0 [d0 [B0 [L0 [A0 O0]]]]].
      rewrite EAv in B0; injection B0 as <-; rewrite Lv in L0; injection L0 as <-.
      destruct (gp_store_word Index64 (Ek k) v args e bv dv E Exact Tv Lv De) as [i' [Ai [_ [Al' [W' [_ Off']]]]]].
      rewrite <- Ha in Ai; injection Ai as Hi.
      exists v, a; split; [exact Iv|split; [exact Sa|split; [congruence|split; [exact W'|]]]].
      rewrite Off', O0, Hi; reflexivity.
    + (* a duplicate's workgroup store *)
      right; split; [exact Mw|].
      pose proof H_inj as HI; unfold gp_injectiveb in HI; apply andb_true_iff in HI as [HA _]; rewrite forallb_forall in HA.
      pose proof (dup_ts g Ig) as IT.
      destruct (gp_injb_split _ _ _ _ (HA _ IT)) as [pre [x [idx [rest [a0 [Sp [NpreT [NrestT _]]]]]]]].
      destruct (gpa_create_split plan g pre x idx rest Sp (H_create g Ig)) as [t [rest' [-> [NpreW [NrestW Aff]]]]].
      pose proof (gp_split_store_sound _ _ _ _ _ _ Sp) as Shape0.
      set (preW := pre ++ [StoreInstruction (ge_view g) x [idx]; ScalarInstruction t gr_sub_op [idx; ge_base g]]).
      assert (Shape : bodyA = gp_prepend preW (RegionDo (StoreInstruction (ge_wview g) x [t]) rest'))
        by (unfold preW; rewrite gpa_prepend_app; exact Shape0).
      assert (NpreW' : ~ In (ge_wview g) (gp_store_views (gp_prepend preW (RegionEnd YieldExit [])))).
      { unfold preW; rewrite gpa_prepend_app, gp_store_views_prepend; intro J; apply in_app_or in J as [J|J];
          [exact (NpreW J)|].
        cbn in J; destruct J as [J|[]]; exact (view_ne g Ig J). }
      pose proof Views as Views'; rewrite Shape in Views'.
      destruct (Other preW (ge_wview g) x t rest' Views' Shape (or_intror (ex_intro _ g (conj Ig eq_refl))) eq_refl NpreW' NrestW)
        as [L1 [rem [m1 [args [Pre [Args Exact]]]]]].
      unfold preW in Pre; destruct (gpa_prefix_app _ _ _ _ _ _ _ _ _ _ _ Pre) as [f0 [L0 [m0 [Pre0 Tail]]]].
      destruct (gpa_ts_index k (ge_view g) pre x idx _ Rk IT Sp _ _ _ _ _ Pre0) as [a [_ [La [Rg Ei]]]].
      rewrite Aff in La; injection La as <-.
      (* the base binding, kept by the prefix *)
      destruct (R_dups g Ig) as [_ [bW [dW [_ [_ [_ [_ [EB [B0 B1]]]]]]]]].
      assert (EB0 : L0 (ge_base g) = Some (ScalarBinding (Bits Index (ge_base_value r d g)))).
      { apply (instruction_prefix_preserves_existing _ _ _ _ _ _ _ _ _ _ Pre0).
        apply gpa_extend_fresh_preserves; [exact ker_i1|exact EB]. }
      unfold ge_base_value in EB0, B0, B1; rewrite (H_cd g Ig) in EB0, B0, B1.
      cbn [eval_instruction_prefix] in Tail; rewrite Ctx in Tail; cbn [bind_execution] in Tail.
      destruct f0 as [|f1]; [discriminate|].
      destruct (eval_instruction_in_context Index64 cfg ctx f1 _ (StoreInstruction (ge_view g) x [idx]) L0 m0)
        as [[L0' m0']|y| |y|y] eqn:Est; cbn [bind_execution] in Tail; try discriminate.
      assert (L0' = L0) as ->.
      { unfold eval_instruction_in_context in Est; rewrite Ctx in Est; cbn [bind_execution] in Est.
        destruct (lookup_runtime_view L0 (ge_view g)); cbn [bind_execution] in Est; try discriminate.
        destruct (lookup_binding L0 x); cbn [bind_execution] in Est; try discriminate.
        destruct (lookup_scalars L0 [idx]); cbn [bind_execution] in Est; try discriminate.
        destruct (eval_runtime_memref_store _ _ _ _ _ _ _); cbn [bind_execution] in Est; try discriminate.
        injection Est as <- _; reflexivity. }
      cbn [eval_instruction_prefix] in Tail; try rewrite Ctx in Tail; cbn [bind_execution] in Tail.
      destruct f1 as [|f2]; [discriminate|].
      unfold eval_instruction_in_context in Tail; rewrite Ctx in Tail; cbn [bind_execution lookup_scalars] in Tail.
      unfold lookup_scalar in Tail; rewrite Ei, EB0 in Tail; cbn [bind_execution] in Tail.
      unfold affine_value in Tail, Rg; cbn [affine_row affine_column affine_constant] in Tail, Rg.
      pose proof (H_cr g Ig) as Cr.
      assert (Bv : 0 <= ge_cr g * r + KA * d <= ge_cr g * r + 1 * k + 0) by (clear - Cr Rk H_r H_d; assert (0 <= ge_cr g * r) by (apply Z.mul_nonneg_nonneg; lia); assert (0 <= KA * d) by (apply Z.mul_nonneg_nonneg; lia); lia).
      rewrite (gr_sub_eval Index64 (ge_cr g * r + 1 * k + 0) (ge_cr g * r + KA * d) Bv ltac:(rewrite gpa_modulus64; lia))
        in Tail; cbn [bind_execution] in Tail.
      destruct (bind_fresh L0 t _) as [L2|y| |y|y] eqn:Bt; cbn [bind_execution] in Tail; try discriminate.
      cbn [eval_instruction_prefix] in Tail; injection Tail as _ <- _.
      unfold bind_fresh in Bt; destruct (L0 t) eqn:Lt; [discriminate|]; injection Bt as <-.
      cbn [lookup_scalars] in Args; unfold lookup_scalar in Args; rewrite Nat.eqb_refl in Args; cbn [bind_execution] in Args.
      injection Args as Ha.
      destruct (wt_link g Ig) as [b0 [d0 [B0' [L0w [A0 O0]]]]].
      rewrite EAv in B0'; injection B0' as <-; rewrite Lv in L0w; injection L0w as <-.
      destruct (gp_store_word Index64 (Ek k) (ge_wview g) args e bv dv E Exact Tv Lv De) as [i' [Ai [_ [Al' [W' [_ Off']]]]]].
      rewrite <- Ha in Ai; injection Ai as Hi.
      exists g; split; [exact Ig|split; [congruence|split; [exact W'|]]].
      assert (Mk : (match k with 0 => 0 | Z.pos y' => Z.pos y' | Z.neg y' => Z.neg y' end) = k) by (destruct k; reflexivity).
      rewrite Mk in Hi; rewrite Off', O0, <- Hi; f_equal; lia.
Qed.
(** The workgroup duplicate's word holds the kept intermediate's word after the kernel's iteration. *)
Theorem gp_kiterA_dup : forall k m m', KA * d <= k < KA * d + KA ->
  eval_region_in_context (3 * sfuel) Index64 cfg ctx YieldExit [] bodyA (Ek k) m = Returned ([], m') ->
  dup_readable dups Etop EA m ->
  forall g n, In g dups -> (n < 4)%nat ->
    phase_cell m' (wa g) (4 * (wo g + (k - KA * d)) + Z.of_nat n) =
    phase_cell m' (galloc (ge_view g)) (4 * (goff (ge_view g) + (ge_cr g * r + k)) + Z.of_nat n).
Proof.
  intros k m m' Rk Run Readable g n Ig Hn.
  pose proof (dup_ts g Ig) as IT.
  destruct (ts_link _ IT) as [bT [dT [BT [LT [AT OT]]]]].
  destruct (wt_link g Ig) as [bW [dW [BW [LW [AW OW]]]]].
  assert (ET : Ek k (ge_view g) = Some bT).
  { unfold gp_extend; destruct (Nat.eqb (ge_view g) (gkf_i1 F)) eqn:E; [apply Nat.eqb_eq in E; rewrite <- E in ker_i1; congruence|exact BT]. }
  assert (EW : Ek k (ge_wview g) = Some bW).
  { unfold gp_extend; destruct (Nat.eqb (ge_wview g) (gkf_i1 F)) eqn:E; [apply Nat.eqb_eq in E; rewrite <- E in ker_i1; congruence|exact BW]. }
  destruct (R_dups g Ig) as [_ [bW' [dW' [_ [_ [_ [_ [EB [B0 B1]]]]]]]]].
  unfold ge_base_value in EB, B0, B1; rewrite (H_cd g Ig) in EB, B0, B1.
  assert (EBk : Ek k (ge_base g) = Some (ScalarBinding (Bits Index (ge_cr g * r + KA * d)))).
  { unfold gp_extend; destruct (Nat.eqb (ge_base g) (gkf_i1 F)) eqn:E; [apply Nat.eqb_eq in E; rewrite <- E in ker_i1; congruence|exact EB]. }
  assert (Diff : view_allocation dT <> view_allocation dW) by (rewrite AT, AW; intro E; exact (wa_global g _ Ig IT (eq_sym E))).
  assert (TA : exists x, m (view_allocation dT) = Some x /\ allocation_readable x = true).
  { apply (Readable g Ig); left; exists bT, dT; split; [rewrite <- (dup_same g Ig); exact BT|split; [exact LT|reflexivity]]. }
  assert (WA : exists x, m (view_allocation dW) = Some x /\ allocation_readable x = true).
  { apply (Readable g Ig); right; exists bW, dW; split; [exact BW|split; [exact LW|reflexivity]]. }
  destruct TA as [aT [TA TR]]; destruct WA as [aW [WA WR]].
  assert (AffK : affine_environment_models Index64 r k (gp_col_facts F) (Ek k)).
  { intros id ex Iin; pose proof (src_aff k Rk id ex Iin) as Hs.
    assert (Agree : forall id, In id (gpp_scope plan) -> Ls k id <> None -> Ek k id = Ls k id).
    { intros id0 S N; unfold gp_extend in *; destruct (Nat.eqb id0 (gkf_i1 F)); [reflexivity|apply agree; assumption]. }
    rewrite (Agree id (scope_col id ex Iin) ltac:(rewrite Hs; discriminate)); exact Hs. }
  pose proof (H_cr g Ig) as Cr.
  assert (Bv : 0 <= ge_cr g * r + KA * d <= ge_cr g * r + k).
  { clear - Cr Rk H_r H_d; assert (0 <= ge_cr g * r) by (apply Z.mul_nonneg_nonneg; lia);
      assert (0 <= KA * d) by (apply Z.mul_nonneg_nonneg; lia); lia. }
  (* the index stays in range: the kept intermediate's affine store index at column k *)
  pose proof H_inj as HI; unfold gp_injectiveb in HI; apply andb_true_iff in HI as [HA _]; rewrite forallb_forall in HA.
  destruct (gp_injb_split _ _ _ _ (HA _ IT)) as [pre [x [idx [rest [a0 [Sp _]]]]]].
  destruct (gpa_create_split plan g pre x idx rest Sp (H_create g Ig)) as [t [rest' [_ [_ [_ Aff]]]]].
  assert (AffA : gp_affine_of (gp_col_facts F) bodyA (ge_view g) =
    Some {| affine_row := ge_cr g; affine_column := 1; affine_constant := 0 |}) by (unfold gp_affine_of; rewrite Sp; exact Aff).
  destruct H_range as [HRA _]; destruct (HRA _ IT) as [a' [Ea' Ra']].
  destruct H_source as [HSA _]; destruct (HSA _ IT) as [Eq _].
  rewrite Eq, AffA in Ea'; injection Ea' as <-.
  assert (Hk : 0 <= k < KA * D) by (clear - Rk H_d; nia).
  pose proof (gp_range_value Rm (KA * D) _ r k Ra' eq_refl H_r Hk) as Rg.
  unfold affine_value in Rg; cbn [affine_row affine_column affine_constant] in Rg.
  assert (Others : forall v, In v (gp_store_views bodyA) -> v <> ge_view g -> v <> ge_wview g ->
     exists bv dv, Ek k v = Some bv /\ runtime_view_layout bv = Some dv /\
       view_allocation dv <> view_allocation dT /\ view_allocation dv <> view_allocation dW).
  { intros v Iv N1 N2.
    destruct (views v (or_intror Iv)) as [bv [dv [Bv' Lv]]].
    assert (Ev : Ek k v = Some bv).
    { unfold gp_extend; destruct (Nat.eqb v (gkf_i1 F)) eqn:E; [apply Nat.eqb_eq in E; rewrite <- E in ker_i1; congruence|exact Bv']. }
    exists bv, dv; split; [exact Ev|split; [exact Lv|]].
    rewrite AT, AW.
    destruct (stores_ts v Iv) as [Its|[g' [Ig' ->]]].
    - destruct (ts_link v Its) as [b2 [d2 [B2 [L2 [A2 _]]]]].
      rewrite Bv' in B2; injection B2 as <-; rewrite Lv in L2; injection L2 as <-.
      rewrite A2; split.
      + intro E; exact (N1 (galloc_inj _ _ Its IT E)).
      + intro E; exact (wa_global g v Ig Its (eq_sym E)).
    - destruct (wt_link g' Ig') as [b2 [d2 [B2 [L2 [A2 _]]]]].
      rewrite Bv' in B2; injection B2 as <-; rewrite Lv in L2; injection L2 as <-.
      rewrite A2; split.
      + intro E; exact (wa_global g' _ Ig' IT E).
      + intro E; exact (N2 (wa_inj _ _ Ig' Ig E)). }
  destruct (gp_creates_value plan g (3 * sfuel) Index64 cfg ctx (Ek k) (Ek k) m [] m' r k (ge_cr g * r + KA * d)
    bT dT bW dW aT aW Ctx (H_create g Ig) (fun id v B => B) AffK Bv ltac:(rewrite gpa_modulus64; lia) EBk ET LT EW LW
    Diff TA TR WA WR Others Run) as [val [LdT LdW]].
  destruct (gp_views_dense EA dense _ _ _ BT LT) as [ET0 DT].
  destruct (gp_views_dense EA dense _ _ _ BW LW) as [EW0 DW].
  pose proof (gp_load_same_cells _ _ _ _ _ _ _ _ _ _ _ _ _ LW DW LT DT LdW LdT n Hn) as C.
  rewrite AW, OW, AT, OT in C.
  replace (k - KA * d) with (ge_cr g * r + k - (ge_cr g * r + KA * d)) by ring; exact C.
Qed.
End KIterA.
