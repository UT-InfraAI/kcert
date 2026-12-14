(** * The multi-group one-role [wgmma] composite kernel as statements (KCert #1706 Wave 3, Split-TF32)

    Extends the one-role [wgmma] kernel of AsyncWgmmaKernel.v with an outer promotion-group loop inside each tile:
    - [wspt_pre]: tile-level register setup (tile origin);
    - group loop [scf.for giv = %c0 to gub step %c1 iter_args(gargs)]:
      - one S1 [sblock] ([wt_sblock]: preload stage 0, window ring loop of depth 2, peeled last window);
      - [wgmma.wait_group 0], [gpu.barrier], [wspt_prom] (register promotion into the carried FP32 accumulators);
    - [wspt_fin]: [NvvmVoteStore], [gpu.barrier], [NvvmVoteRead], [wspt_epi] (epilogue / split fallback), [gpu.barrier].

    Each group reuses the S1 [pro_run] / [wins_run] / [pro_settle] / [wins_settle] lemmas of AsyncWgmmaOneRole.v and
    [mk_wt_ok] / [wkt_trace_eq] of AsyncWgmmaKernel.v, proving [bridge_safe /\ thread_settled] for every branch and
    trip-count oracle ([wsp_gate_one_role]). *)
From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncProjection AsyncEpochBridge
  AsyncRingOneRole AsyncSchedBlock AsyncOpConsistency AsyncPrimGuard AsyncKernelExt AsyncVxKernel
  AsyncWgmmaOneRole AsyncWgmmaKernel.
Import ListNotations.
Open Scope list_scope.

(** ** Part 1: Multi-group abstract program on [AsyncWgmmaOneRole] *)
Section WgSplitProgram.
Variable n : nat.
Variable vs : slot_id.
Hypothesis Hvs : vs < n.
Variable stg : nat -> list slot_id.
Variable AR : list reg_id.
Hypothesis Hstg : stg_ok n vs 2 stg.

Record wsp_tile : Type := mk_wsp_tile {
  wst_pre : list epoch_action;
  wst_groups : list (wtile * list epoch_action);
  wst_epi : list epoch_action
}.

Definition wsp_grp_acts (gp : wtile * list epoch_action) : list epoch_action :=
  let '(t, prom) := gp in
  pro_acts 2 t ++ concat (map (win_acts 2 t) (seq 0 (wk_nw t))) ++ [ActWgmmaWait 0 0; wbar] ++ prom.

Definition wsp_tile_acts (t : wsp_tile) (g : nat) : list epoch_action :=
  wst_pre t ++ concat (map wsp_grp_acts (wst_groups t)) ++
  [ActVoteStore 0 vs 4 g false; wbar; ActVoteRead 0 vs 4 g] ++ wst_epi t ++ [wbar].

Definition wsp_prog (pre : list epoch_action) (ts : list wsp_tile) : list epoch_action :=
  pre ++ concat (map (fun p => wsp_tile_acts (snd p) (fst p)) (combine (seq 0 (length ts)) ts)).

Definition wsp_grp_ok (gp : wtile * list epoch_action) : Prop :=
  wtile_ok 2 stg AR (fst gp) /\ forallb is_sc0 (snd gp) = true.

Definition wsp_tile_ok (t : wsp_tile) : Prop :=
  forallb is_sc0 (wst_pre t) = true /\ Forall wsp_grp_ok (wst_groups t) /\ forallb is_sc0 (wst_epi t) = true.

(** Tile start invariant: [tinv] with synced vote (rd = false) so 0 groups still permits VoteStore. *)
Definition tsinv (g : nat) (a : wa) : Prop :=
  wq a = [] /\ wps a = [] /\ wpr a = [] /\ length (waw a) = n /\ length (waf a) = n /\
  (wv a = None \/ exists g', wv a = Some (g', true, false) /\ g' < g).

Lemma tsinv_tinv : forall g a, tsinv g a -> tinv n g a.
Proof.
  intros g a (H1 & H2 & H3 & H4 & H5 & Hv). refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 _))))).
  destruct Hv as [->|(g' & -> & L)]; [left; reflexivity|right; exists g', true, false; split; [reflexivity|exact L]].
Qed.

Lemma wsp_grp_run : forall gp g a, wsp_grp_ok gp -> tsinv g a ->
  exists a', wrun n vs a (wsp_grp_acts gp) = Some a' /\ tsinv g a'.
Proof.
  intros [t prom] g a [Ht Hprom] Hi. unfold wsp_grp_acts.
  rewrite wrun_app.
  destruct (pro_run n vs Hvs 2 ltac:(lia) stg AR Hstg t g a Ht (tsinv_tinv g a Hi)) as (a1 & R1 & H1).
  rewrite R1. rewrite wrun_app.
  destruct (wins_run n vs Hvs 2 ltac:(lia) stg AR Hstg t g (wk_nw t) 0 a1 Ht ltac:(lia) H1) as (a2 & R2 & H2).
  rewrite R2. rewrite wrun_app.
  destruct H2 as (Hs & Hp & _ & Hw & Hf & Hv & _).
  cbn [wrun]. rewrite step_wait. cbn [wrun]. rewrite step_bar. cbn [wrun wq wps wpr wt waw waf wv].
  rewrite Nat.sub_0_r, skipn_all.
  set (v3 := match wv a2 with Some (g0, _, _) => Some (g0, true, false) | None => None end).
  set (a3 := mk_wa [] (wps a2) (wpr a2) (wt a2) (waw a2) (waf a2) v3).
  assert (Hr3 : wregs a3 = []) by (unfold wregs, a3; cbn; rewrite Hp; reflexivity).
  destruct (sc0_run n vs prom a3 Hprom Hr3) as (t4 & R4). rewrite R4.
  eexists. split; [reflexivity|].
  unfold tsinv, wset, a3. cbn [wq wps wpr waw waf wv].
  refine (conj eq_refl (conj Hs (conj Hp (conj Hw (conj Hf _))))).
  destruct Hv as [Ev|(g' & Ev & L)]; unfold v3; rewrite Ev; [left; reflexivity|right; exists g'; split; [reflexivity|exact L]].
Qed.

Lemma wsp_grps_run : forall gps g a, Forall wsp_grp_ok gps -> tsinv g a ->
  exists a', wrun n vs a (concat (map wsp_grp_acts gps)) = Some a' /\ tsinv g a'.
Proof.
  induction gps as [|gp gps IH]; intros g a Hg Hi; [exists a; split; [reflexivity|exact Hi]|].
  inversion Hg as [|? ? Hgp Hg']; subst. cbn [map concat]. rewrite wrun_app.
  destruct (wsp_grp_run gp g a Hgp Hi) as (a1 & R1 & H1). rewrite R1. exact (IH g a1 Hg' H1).
Qed.

Lemma wsp_tile_run : forall t g a, wsp_tile_ok t -> tsinv g a ->
  exists a', wrun n vs a (wsp_tile_acts t g) = Some a' /\ tsinv (S g) a'.
Proof.
  intros t g a (Hpre & Hgs & Hepi) (H1 & H2 & H3 & H4 & H5 & Hv).
  unfold wsp_tile_acts. rewrite wrun_app.
  assert (Hr0 : wregs a = []) by (unfold wregs; rewrite H1, H3; reflexivity).
  destruct (sc0_run n vs (wst_pre t) a Hpre Hr0) as (t1 & R1). rewrite R1.
  assert (Ha1 : tsinv g (wset a t1)) by (unfold tsinv, wset; cbn; repeat split; assumption).
  rewrite wrun_app.
  destruct (wsp_grps_run (wst_groups t) g (wset a t1) Hgs Ha1) as (a2 & R2 & H2'). rewrite R2.
  destruct H2' as (Aq & Aps & Apr & Aw & Af & Av).
  rewrite wrun_app.
  assert (Hv_step : wrun n vs a2 [ActVoteStore 0 vs 4 g false; wbar; ActVoteRead 0 vs 4 g] =
                    Some (mk_wa (wq a2) (wps a2) (wpr a2) (wt a2) (waw a2) (waf a2) (Some (g, true, true)))).
  { destruct a2 as [q ps pr tt aw af v]; cbn in Av.
    destruct Av as [->|(g' & -> & L)]; cbn [wrun wstep wq wps wpr wt waw waf wv];
      repeat (rewrite ?Nat.eqb_refl, ?step_bar; try rewrite (proj2 (Nat.ltb_lt _ _) L);
              cbn [andb negb wstep wrun wq wps wpr wt waw waf wv]); reflexivity. }
  rewrite Hv_step. rewrite wrun_app.
  set (a3 := mk_wa (wq a2) (wps a2) (wpr a2) (wt a2) (waw a2) (waf a2) (Some (g, true, true))).
  assert (Hr3 : wregs a3 = []) by (unfold wregs, a3; cbn; rewrite Aq, Apr; reflexivity).
  destruct (sc0_run n vs (wst_epi t) a3 Hepi Hr3) as (t4 & R4). rewrite R4.
  cbn [wrun]. rewrite step_bar. cbn [wrun wset a3 wq wps wpr wt waw waf wv].
  eexists. split; [reflexivity|].
  unfold tsinv; cbn [wq wps wpr waw waf wv].
  refine (conj Aq (conj Aps (conj Apr (conj Aw (conj Af _))))).
  right; exists g; split; [reflexivity|lia].
Qed.

Lemma wsp_tiles_run : forall ts g a, Forall wsp_tile_ok ts -> tsinv g a ->
  exists a', wrun n vs a (concat (map (fun p => wsp_tile_acts (snd p) (fst p)) (combine (seq g (length ts)) ts))) = Some a' /\
    tsinv (g + length ts) a'.
Proof.
  induction ts as [|t ts IH]; intros g a Hts Ha; [exists a; rewrite Nat.add_0_r; split; [reflexivity|exact Ha]|].
  inversion Hts as [|? ? Ht Hts']; subst. cbn [length seq combine map concat fst snd]. rewrite wrun_app.
  destruct (wsp_tile_run t g a Ht Ha) as (a1 & R1 & H1). rewrite R1.
  destruct (IH (S g) a1 Hts' H1) as (a2 & R2 & H2). exists a2. split; [exact R2|].
  replace (g + S (length ts)) with (S g + length ts) by lia. exact H2.
Qed.

Lemma wsp_grp_settle : forall gp, wsp_grp_ok gp -> runs_to (sat vs) (sat vs) (wsp_grp_acts gp).
Proof.
  intros [t prom] [Ht Hprom]. unfold wsp_grp_acts.
  apply (runs_to_app _ (sat vs)); [intros t0 Ht0; exact (pro_settle n vs Hvs 2 ltac:(lia) stg AR Hstg t Ht t0 (sat_tst vs t0 Ht0))|].
  apply (runs_to_app _ (sat vs)); [exact (wins_settle n vs Hvs 2 ltac:(lia) stg AR Hstg t _ Ht)|].
  apply (runs_to_app _ (sat vs) _ [ActWgmmaWait 0 0; wbar]).
  { change [ActWgmmaWait 0 0; wbar] with ([ActWgmmaWait 0 0] ++ [wbar]).
    apply (runs_to_app _ (qv vs)); [intros t0 H0; exact (wait_settle vs 0 t0 (proj2 H0))|exact (bar_settle vs)]. }
  exact (sc0s_settle prom (sat vs) Hprom).
Qed.

Lemma wsp_tile_settle : forall t g, wsp_tile_ok t -> runs_to (sat vs) (sat vs) (wsp_tile_acts t g).
Proof.
  intros t g (Hpre & Hgs & Hepi). unfold wsp_tile_acts.
  apply (runs_to_app _ (sat vs)); [exact (sc0s_settle _ _ Hpre)|].
  apply (runs_to_app _ (sat vs)).
  { induction Hgs as [|gp gps Hgp _ IH]; [intros t0 Ht0; exists t0; split; [reflexivity|exact Ht0]|].
    cbn [map concat]. exact (runs_to_app _ (sat vs) _ _ _ (wsp_grp_settle gp Hgp) IH). }
  apply (runs_to_app _ (tst vs) _ [ActVoteStore 0 vs 4 g false; wbar; ActVoteRead 0 vs 4 g]).
  { intros t0 ((A & B & C & D & E & F & G & I0) & Q). destruct t0 as [w0 rd0 mb0 f0 fm0 ar0 ae0 l0 cp0 wg0 bk0].
    cbn in A, B, C, D, E, F, G, I0. subst.
    eexists. split; [reflexivity|]. split; [repeat split; intros s [->|[]]; reflexivity|exact Q]. }
  apply (runs_to_app _ (tst vs)); [exact (sc0s_settle _ _ Hepi)|].
  intros t0 Ht0. exact (bar_settle vs t0 (proj2 Ht0)).
Qed.

Theorem wsp_prog_one_role : forall pre ts, forallb is_sc0 pre = true -> Forall wsp_tile_ok ts ->
  bridge_safe (wst0 n) (solo (wsp_prog pre ts)) /\ thread_settled (wsp_prog pre ts).
Proof.
  intros pre ts Hpre Hts. split.
  - apply (wrun_bridge_safe n vs Hvs). unfold wsp_prog. rewrite wrun_app.
    destruct (sc0_run n vs pre (wa0 n) Hpre eq_refl) as (t1 & R1). rewrite R1.
    assert (Hi : tsinv 0 (wset (wa0 n) t1)) by (unfold tsinv, wset, wa0; cbn; rewrite !repeat_length; repeat split; auto).
    destruct (wsp_tiles_run ts 0 _ Hts Hi) as (a & R2 & _). rewrite R2. discriminate.
  - unfold thread_settled, wsp_prog.
    assert (Hrun : runs_to (sat vs) (sat vs) (pre ++ concat (map (fun p => wsp_tile_acts (snd p) (fst p)) (combine (seq 0 (length ts)) ts)))).
    { apply (runs_to_app _ (sat vs)); [exact (sc0s_settle pre (sat vs) Hpre)|].
      generalize 0 as g. induction Hts as [|t ts Ht _ IH]; intros g.
      - intros t0 Ht0; exists t0; split; [reflexivity|exact Ht0].
      - cbn [length seq combine map concat fst snd].
        exact (runs_to_app _ (sat vs) _ _ _ (wsp_tile_settle t g Ht) (IH (S g))). }
    destruct (Hrun thread_sync0 (sat0 vs)) as (t' & E & _). rewrite E. discriminate.
Qed.
End WgSplitProgram.

(** ** Part 2: Statement-level Split-TF32 kernel, decidable checks, and gate *)
Record wsptile : Type := mk_wsptile {
  wspt_pre : async_mlir_stmt;
  wspt_giv : string;
  wspt_gub : string;
  wspt_gargs : list loop_arg;
  wspt_gpre : async_mlir_stmt;
  wspt_gr0 : async_mlir_stmt;
  wspt_gseg : wseg;
  wspt_gliss : async_mlir_stmt;
  wspt_glmid : async_mlir_stmt;
  wspt_gprom : async_mlir_stmt;
  wspt_vname : string;
  wspt_vpred : string;
  wspt_vread : string;
  wspt_epi : async_mlir_stmt
}.

Record wspkernel : Type := mk_wspkernel {
  wsp_init : async_mlir_stmt;
  wsp_tiv : string;
  wsp_tlo : string;
  wsp_tup : string;
  wsp_tst : string;
  wsp_ktile : wsptile
}.

Definition wspt_wkt (t : wsptile) : wktile :=
  mk_wktile (wspt_gpre t) (wspt_gr0 t) (wspt_gseg t) (wspt_gliss t) (wspt_glmid t)
    (wspt_vname t) (wspt_vpred t) (wspt_vread t) AsyncSkip.

Definition wspt_sblock (t : wsptile) : sblock := wt_sblock (wspt_wkt t).

Definition wspt_fin (vb : nat) (t : wsptile) : async_mlir_stmt :=
  AsyncSeq (AsyncNvvm (NvvmVoteStore (wspt_vname t) (mk_smem_slot_ref vb 0) 4 (wspt_vpred t)))
    (AsyncSeq sbar (AsyncSeq (AsyncNvvm (NvvmVoteRead (wspt_vread t) [(mk_smem_slot_ref vb 0, 4)]))
      (AsyncSeq (wspt_epi t) sbar))).

Definition wsp_prog_stmt (vb : nat) (k : wspkernel) : async_mlir_stmt :=
  let t := wsp_ktile k in
  AsyncSeq (wsp_init k)
    (AsyncFor (wsp_tiv k) "%c0"%string (wsp_tup k) "%c1"%string []
      (AsyncSeq (wspt_pre t)
        (AsyncSeq
          (AsyncFor (wspt_giv t) "%c0"%string (wspt_gub t) "%c1"%string (wspt_gargs t)
            (AsyncSeq (sb_prog (wspt_sblock t)) (AsyncSeq (s_wait 0) (AsyncSeq sbar (wspt_gprom t)))))
          (wspt_fin vb t)))).

Section WspTrace.
Variable rs : ring_spec.
Variable vb : nat.
Variable bo : list nat -> bool.
Variable tc : list nat -> nat.

Definition wsp_grp_trace (p : list nat) (g : nat) (t : wsptile) : list epoch_action :=
  wsbt rs bo tc (p ++ [0]) (wspt_sblock t) ++
  wtr rs bo tc g (p ++ [1]) (AsyncSeq (s_wait 0) (AsyncSeq sbar (wspt_gprom t))).

Definition wspt_trace (p : list nat) (i : nat) (t : wsptile) : list epoch_action :=
  wtr rs bo tc i (p ++ [0]) (wspt_pre t) ++
  concat (map (fun g => wsp_grp_trace (p ++ [1; 0; g]) g t) (seq 0 (tc (p ++ [1; 0])))) ++
  wtr rs bo tc i (p ++ [1; 1]) (wspt_fin vb t).

Definition wsp_trace (k : wspkernel) : list epoch_action :=
  wtr rs bo tc 0 [0] (wsp_init k) ++
  concat (map (fun i => wspt_trace [1; i] i (wsp_ktile k)) (seq 0 (tc [1]))).
End WspTrace.

Section WspCheck.
Variable rs : ring_spec.
Variable ob : list nat.
Variable vb : nat.
Variable AR : list reg_id.

Definition wspt_okb (t : wsptile) : bool :=
  epi_okb (wspt_pre t) && wkt_okb ob AR (wspt_wkt t) && epi_okb (wspt_gprom t) && epi_okb (wspt_epi t).

Definition wsp_okb (k : wspkernel) : bool :=
  lay_okb rs ob vb && sc_okb (wsp_init k) && wspt_okb (wsp_ktile k).

Theorem wsp_one_role : forall k, wsp_okb k = true -> forall bo tc,
  bridge_safe (wst0 (wn rs ob vb)) (solo (wsp_trace rs vb bo tc k)) /\ thread_settled (wsp_trace rs vb bo tc k).
Proof.
  intros k Hk bo tc. unfold wsp_okb in Hk. repeat rewrite andb_true_iff in Hk.
  destruct Hk as ((Hlay & Hini) & Ht).
  unfold wspt_okb in Ht. repeat rewrite andb_true_iff in Ht.
  destruct Ht as (((Hpre & Hwkt) & Hprom) & Hepi).
  set (t := wsp_ktile k).
  set (mk_g := fun p g => (mk_wt rs ob bo tc p g (wspt_wkt t), wtr rs bo tc g (((p ++ [1]) ++ [1]) ++ [1]) (wspt_gprom t))).
  set (mk_t := fun i =>
    let p := [1; i] in
    mk_wsp_tile
      (wtr rs bo tc i (p ++ [0]) (wspt_pre t))
      (map (fun g => mk_g (p ++ [1; 0; g]) g) (seq 0 (tc (p ++ [1; 0]))))
      (wtr rs bo tc i (((((p ++ [1; 1]) ++ [1]) ++ [1]) ++ [1]) ++ [0]) (wspt_epi t))).
  set (ts := map mk_t (seq 0 (tc [1]))).
  assert (Etr : wsp_trace rs vb bo tc k = wsp_prog (wvs rs vb) (wtr rs bo tc 0 [0] (wsp_init k)) ts).
  { unfold wsp_trace, wsp_prog. f_equal.
    assert (Hcomb : forall (T : Type) (F : T -> nat -> list epoch_action) (g : nat -> T) k0 a0,
      concat (map (fun q => F (snd q) (fst q)) (combine (seq a0 k0) (map g (seq a0 k0)))) = concat (map (fun i => F (g i) i) (seq a0 k0))).
    { intros T F g k0. induction k0 as [|k0 IH]; intros a0; [reflexivity|]. cbn [seq map combine concat fst snd]. f_equal. apply IH. }
    unfold ts. rewrite length_map, length_seq, Hcomb. f_equal. apply map_ext. intros i.
    unfold wspt_trace, wsp_tile_acts, mk_t; cbn [wst_pre wst_groups wst_epi]. fold t. f_equal. f_equal.
    - rewrite map_map. f_equal. apply map_ext. intros g.
      unfold wsp_grp_trace, wsp_grp_acts, mk_g, s_wait, sbar.
      assert (Esb : wsbt rs bo tc (( [1; i] ++ [1; 0; g] ) ++ [0]) (wspt_sblock t) =
                    pro_acts 2 (mk_wt rs ob bo tc ([1; i] ++ [1; 0; g]) g (wspt_wkt t)) ++
                    concat (map (win_acts 2 (mk_wt rs ob bo tc ([1; i] ++ [1; 0; g]) g (wspt_wkt t)))
                                (seq 0 (wk_nw (mk_wt rs ob bo tc ([1; i] ++ [1; 0; g]) g (wspt_wkt t)))))).
      { pose proof (wkt_trace_eq rs ob vb Hlay bo tc ([1; i] ++ [1; 0; g]) g (wspt_wkt t)) as E.
        unfold wkt_trace, wtile_acts in E. rewrite (fin_tr rs ob vb Hlay) in E.
        unfold fin_acts in E. cbn [mk_wt wk_epi] in E.
        rewrite !app_assoc in E. apply app_inv_tail in E. apply app_inv_tail in E. exact E. }
      rewrite Esb. unfold wtr at 1. cbn [stmt_trace lower_nvvm_op flat_map map app].
      change (stmt_trace T128 bo tc (wcfg rs) [0] false) with (wtr rs bo tc).
      unfold wbar, threads_sum. cbn [fold_right T128 Nat.add app]. rewrite <- !app_assoc. reflexivity.
    - unfold wspt_fin, sbar. unfold wtr at 1. cbn [stmt_trace lower_nvvm_op flat_map map app snd].
      rewrite !(vote_slot rs ob vb Hlay). change (stmt_trace T128 bo tc (wcfg rs) [0] false) with (wtr rs bo tc).
      unfold wbar, threads_sum. cbn [fold_right T128 Nat.add app]. rewrite <- ?app_assoc. reflexivity. }
  rewrite Etr.
  apply (wsp_prog_one_role (wn rs ob vb) (wvs rs vb) (wvs_lt rs ob vb) (wstg rs ob) AR (wstg_ok rs ob vb Hlay)).
  - exact (sc_tr rs [] bo tc _ 0 [0] Hini).
  - unfold ts. apply Forall_forall. intros x Hx. apply in_map_iff in Hx as (i & <- & _).
    unfold wsp_tile_ok, mk_t; cbn.
    refine (conj (epi_tr rs [] bo tc _ i _ Hpre) (conj _ (epi_tr rs [] bo tc _ i _ Hepi))).
    apply Forall_forall. intros y Hy. apply in_map_iff in Hy as (g & <- & _).
    unfold wsp_grp_ok, mk_g; cbn.
    split; [exact (mk_wt_ok rs ob vb AR Hlay bo tc _ g (wspt_wkt t) Hwkt)|exact (epi_tr rs [] bo tc _ g _ Hprom)].
Qed.

Definition wsp_gate (threads : role_id -> nat) (uc : list string) (sig : list (string * string))
    (plan : smem_plan) (k : wspkernel) : bool :=
  wsp_okb k && vk_ext_okb rs threads uc sig plan (wsp_prog_stmt vb k).

Theorem wsp_gate_one_role : forall threads uc sig plan k, wsp_gate threads uc sig plan k = true ->
  forall bo tc, bridge_safe (wst0 (wn rs ob vb)) (solo (wsp_trace rs vb bo tc k)) /\ thread_settled (wsp_trace rs vb bo tc k).
Proof.
  intros threads uc sig plan k H. apply andb_prop in H as [Hk _]. exact (wsp_one_role k Hk).
Qed.
End WspCheck.

(** ** Printing a multi-group Split-TF32 kernel *)
Section WspPrint.
Local Open Scope string_scope.
Variable h : async_print_hook.
Variable vb : nat.

Definition print_wspk (ind : string) (k : wspkernel) : string :=
  let t := wsp_ktile k in
  let ind1 := ind ++ "  " in
  let ind2 := ind1 ++ "  " in
  print_async_mlir_stmt_with h None ind (wsp_init k) ++
  ind ++ "scf.for " ++ wsp_tiv k ++ " = " ++ wsp_tlo k ++ " to " ++ wsp_tup k ++ " step " ++ wsp_tst k ++ " {" ++ nvvm_newline ++
  print_async_mlir_stmt_with h None ind1 (wspt_pre t) ++
  loop_head (aph_ty h) ind1 (wspt_giv t) "%c0" (wspt_gub t) "%c1" (wspt_gargs t) ++
  fst (print_sb h ind2 "%c0" (wspt_sblock t)) ++
  print_at h ind2 "%c0" (AsyncSeq (s_wait 0) (AsyncSeq sbar (wspt_gprom t))) ++
  (match wspt_gargs t with
   | [] => ""
   | _ => ind2 ++ "scf.yield " ++ nvvm_join ", " (acc_yields (wspt_gargs t)) ++ " : " ++
          nvvm_join ", " (map (la_type (aph_ty h)) (wspt_gargs t)) ++ nvvm_newline
   end) ++
  ind1 ++ "}" ++ nvvm_newline ++
  print_at h ind1 "%c0" (wspt_fin vb t) ++
  ind ++ "}" ++ nvvm_newline.
End WspPrint.
