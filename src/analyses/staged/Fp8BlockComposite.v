(** * The async-sync-proved blockwise-scaled FP8 (E4M3FN/E5M2) [wgmma] GEMM composite (KCert #1706 Wave 3)

    Replaces the inline-PTX kernel of emit/Fp8BlockPrinter.v ([contraction.fp8_block_mma_gemm])
    with a typed MLIR [nvvm.wgmma.mma_async] (<e4m3>/<e5m2>, m64n8k32) composite proved under
    AsyncWgmmaOneRole.v ([bridge_safe /\ thread_settled]):
    - 2 shared-memory operand buffers of depth 1 (4096 B each, SW32): buffer 0 for A
      (64 rows x 32 bytes = 2048 B) and buffer 1 for B (8 columns x 32 bytes = 256 B);
    - Per K-block [blk in 0..blocks): all 128 threads pack 4 FP8 bytes per [i32] word into
      SW32 shared memory ([NvvmSmemStoreN]), fence + barrier, zero-seed the 4-[f32] wgmma
      accumulator ([NvvmWgmmaAccZero]), issue one [NvvmWgmmaMmaAsyncFp8Fmt] (m64n8k32,
      e4m3/e5m2 across all four format pairs, scale_d=1, scale_a=1, scale_b=1), commit +
      wait_group 0, read [d0..d3] ([NvvmWgmmaAccRead]), and apply the source's exact non-FMA
      update [acc_i := addf(acc_i, mulf(d_i, scale))] followed by a barrier;
    - After the block loop, each thread stores its 4 output cells [(base_row + {0,8}, base_col + {0,1})]
      guarded by [row < rows]. *)
From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingConversions NormalizedFloating NormalizedTypes NormalizedPrimitive ScalarOps.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncOpConsistency AsyncPrimGuard
  AsyncKernelExt AsyncProjection AsyncEpochBridge AsyncRingOneRole AsyncSchedBlock AsyncVxKernel AsyncWgmmaOneRole AsyncWgmmaKernel
  AsyncGenMonad WgmmaTf32Composite.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Notation "x <- m ;; k" := (bind m (fun x => k)) (at level 61, m at next level, right associativity).
Local Notation "m ;;; k" := (bind m (fun _ => k)) (at level 61, right associativity).

(** ** Part 1: Statement-level FP8 block kernel, decidable checks, and one-role proof *)
Record fbkernel : Type := mk_fbkernel {
  fb_init : async_mlir_stmt;
  fb_cond : string;
  fb_biv : string;
  fb_bub : string;
  fb_bargs : list loop_arg;
  fb_stage : async_mlir_stmt;
  fb_acc0 : async_mlir_stmt;
  fb_iss : async_mlir_stmt;
  fb_post : async_mlir_stmt;
  fb_store : async_mlir_stmt
}.

Definition fb_ob : list nat := [0; 1].
Definition fb_rs : ring_spec :=
  mk_ring_spec [0] 1 (fun _ => 1) (fun b => b) 1 false (fun _ => false) (fun _ => 1).
Definition fb_plan : smem_plan :=
  mk_smem_plan
    [mk_smem_region 0 0 wc_slot_bytes;
     mk_smem_region 1 wc_slot_bytes wc_slot_bytes]
    (2 * wc_slot_bytes) (2 * wc_slot_bytes + 1056).

Definition fb_block_body (k : fbkernel) : async_mlir_stmt :=
  AsyncSeq (fb_stage k)
    (AsyncSeq s_fence
      (AsyncSeq sbar
        (AsyncSeq (fb_acc0 k)
          (AsyncSeq s_wf
            (AsyncSeq (fb_iss k)
              (AsyncSeq s_commit
                (AsyncSeq (s_wait 0)
                  (AsyncSeq (fb_post k) sbar)))))))).

Definition fb_prog (k : fbkernel) : async_mlir_stmt :=
  AsyncSeq (fb_init k)
    (AsyncBranchIf (fb_cond k)
      (AsyncSeq
        (AsyncFor (fb_biv k) "%c0"%string (fb_bub k) "%c1"%string (fb_bargs k) (fb_block_body k))
        (fb_store k))
      None).

Definition fb_trace (bo : list nat -> bool) (tc : list nat -> nat) (k : fbkernel) : list epoch_action :=
  stmt_trace T128 bo tc (wcfg fb_rs) [0] false 0 [] (fb_prog k).

(** Decidable checks on [fbkernel] for [AR = [group]] *)
Definition fb_acc0_okb (AR : list reg_id) (s : async_mlir_stmt) : bool :=
  match s with
  | AsyncNvvm (NvvmWgmmaAccZero _ _ g) => nat_in_list g AR
  | _ => false
  end.

Definition fb_iss_okb (AR : list reg_id) (s : async_mlir_stmt) : bool :=
  match s with
  | AsyncNvvm (NvvmWgmmaMmaAsyncFp8 acc da db _ _ _ _ _ _)
  | AsyncNvvm (NvvmWgmmaMmaAsyncFp8Fmt _ _ acc da db _ _ _ _ _ _) =>
      op_ref_okb fb_ob 0 da && op_ref_okb fb_ob 0 db &&
      negb (Nat.eqb (ssr_buf da) (ssr_buf db)) && nat_in_list (arr_reg_group acc) AR
  | _ => false
  end.

Definition fb_okb (AR : list reg_id) (k : fbkernel) : bool :=
  sc_okb (fb_init k) &&
  ref_okb' fb_ob AR 0 (fb_stage k) &&
  fb_acc0_okb AR (fb_acc0 k) &&
  fb_iss_okb AR (fb_iss k) &&
  epi_okb (fb_post k) &&
  sc_okb (fb_store k).

(** ** Proof of [bridge_safe /\ thread_settled] directly on [AsyncWgmmaOneRole] *)
Section FbSound.
Variable AR : list reg_id.

Let n : nat := 3.
Let vs : slot_id := 2.
Lemma fb_vs_lt : vs < n. Proof. unfold n, vs; lia. Qed.

Definition fb_st_okb (a : epoch_action) : bool :=
  is_scx AR a || match a with ActGenericWrite 0 s => nat_in_list s [0; 1] | _ => false end.

Lemma fb_stage_tr : forall bo tc s it p,
  ref_sb fb_ob AR 0 s = true ->
  forallb fb_st_okb (wtr fb_rs bo tc it p s) = true /\
  written (wtr fb_rs bo tc it p s) = st_bufs s.
Proof.
  intros bo tc.
  induction s as [pr|op|dd pt sl ww|v pt sl ww|nn|iv lo up st ia b IH|pr a e t eo IHt IHe|c t eo IHt IHe|a b IHa IHb| |lc lb IHl|vc vrs vt ve IHvt IHve]
    using sb_stmt_ind; intros it p H.
  all: try (pose proof (scx_tr fb_rs [] AR bo tc _ it p H) as S; split;
         [apply forallb_forall; intros x Hx; unfold fb_st_okb; apply orb_true_intro; left; exact (proj1 (forallb_forall _ _) S x Hx)
         |cbn [st_bufs]; clear -S; induction (wtr fb_rs bo tc it p _) as [|y l IHl]; [reflexivity|];
          cbn in S |- *; apply andb_prop in S as [S1 S2];
          destruct y; try discriminate; destruct r; try discriminate; exact (IHl S2)]).
  - destruct op;
      try (pose proof (scx_tr fb_rs [] AR bo tc _ it p H) as S; split;
           [apply forallb_forall; intros x Hx; unfold fb_st_okb; apply orb_true_intro; left; exact (proj1 (forallb_forall _ _) S x Hx)
           |cbn [st_bufs]; clear -S; induction (wtr fb_rs bo tc it p _) as [|y l IHl]; [reflexivity|];
            cbn in S |- *; apply andb_prop in S as [S1 S2];
            destruct y; try discriminate; destruct r; try discriminate; exact (IHl S2)]).
    cbn [ref_sb] in H. apply andb_prop in H as [Hr Hv].
    unfold op_ref_okb in Hr. apply andb_prop in Hr as [Hs0 Hb]. apply Nat.eqb_eq in Hs0.
    destruct dst_slot as [? b0 s0]; cbn in Hs0, Hb; subst.
    assert (E : acc_slot_index (wcfg fb_rs) {| ssr_ptr_ssa := ssr_ptr_ssa; ssr_buf := b0; ssr_stage := 0 |} it = b0)
      by (cbn; unfold rs_slot_index; cbn; lia).
    unfold wtr. cbn [stmt_trace lower_nvvm_op flat_map]. rewrite app_nil_r, E. split.
    + rewrite forallb_app. apply andb_true_intro. split.
      * apply forallb_forall. intros x Hx. apply in_map_iff in Hx as (y & <- & Hy).
        unfold fb_st_okb, is_scx. apply orb_true_intro. left. exact (proj1 (forallb_forall _ _) Hv y Hy).
      * cbn [forallb]. rewrite andb_true_r. unfold fb_st_okb. apply orb_true_intro. right. exact Hb.
    + unfold written. rewrite flat_map_app. cbn [flat_map st_bufs]. rewrite app_nil_r.
      match goal with |- ?l ++ _ = _ => replace l with (@nil slot_id) end; [reflexivity|].
      clear. induction (map fst (smem_store_words w0 ws)) as [|y l IHl]; [reflexivity|exact IHl].
  - cbn [ref_sb] in H. apply andb_prop in H as [H1 H2].
    destruct (IHa it (p ++ [0]) H1) as [A1 W1]. destruct (IHb it (p ++ [1]) H2) as [A2 W2].
    unfold wtr in *. cbn [stmt_trace st_bufs]. split.
    + rewrite forallb_app, A1, A2. reflexivity.
    + unfold written in *. rewrite flat_map_app, W1, W2. reflexivity.
Qed.

Lemma fb_nth_set_av : forall l s t, t < length l ->
  nth t (set_av l s) false = if Nat.eqb t s then true else nth t l false.
Proof.
  induction l as [|b l IH]; intros s t Ht; [cbn in Ht; lia|].
  destruct s as [|s], t as [|t]; cbn in *; try reflexivity; apply IH; lia.
Qed.

Lemma fb_stage_run : forall l a,
  forallb fb_st_okb l = true ->
  wq a = [] -> wps a = [] -> wpr a = [] -> length (waw a) = n ->
  exists a', wrun n vs a l = Some a' /\
    wq a' = [] /\ wps a' = [] /\ wpr a' = [] /\ length (waw a') = n /\
    (forall s, In s (written l) -> nth s (waw a') false = true).
Proof.
  induction l as [|x l IH]; intros a Hk Hq Hps Hpr Hlen.
  - exists a. repeat split; try assumption. intros s [].
  - cbn [forallb] in Hk. apply andb_prop in Hk as [Hx Hl].
    unfold fb_st_okb in Hx. apply orb_true_iff in Hx as [Hsc|Hsw].
    + assert (Ew : written (x :: l) = written l).
      { destruct x; try discriminate Hsc; destruct r; try discriminate Hsc; reflexivity. }
      rewrite Ew.
      assert (Hstep : exists a1, wstep n vs a x = Some a1 /\ wq a1 = [] /\ wps a1 = [] /\ wpr a1 = [] /\ waw a1 = waw a).
      { destruct x; try discriminate Hsc; destruct r; try discriminate Hsc;
        unfold wstep, wregs; rewrite Hq, Hpr; cbn; eexists; repeat split; try assumption. }
      destruct Hstep as (a1 & E1 & Q1 & P1 & R1 & W1).
      cbn [wrun]. rewrite E1.
      destruct (IH a1 Hl Q1 P1 R1 (eq_trans (f_equal (@length _) W1) Hlen)) as (a2 & E2 & Q2 & P2 & R2 & L2 & Aw2).
      exists a2. repeat split; assumption.
    + destruct x; try discriminate Hsw; destruct r; try discriminate Hsw.
      assert (Hs : s = 0 \/ s = 1) by (apply nat_in_list_true_iff in Hsw; destruct Hsw as [<-|[<-|[]]]; auto).
      assert (Hslt : s < n) by (unfold n; lia).
      assert (Hsvs : s <> vs) by (unfold vs; lia).
      cbn [wrun wstep]. unfold slot_free, wgq_a. rewrite Hq, Hps.
      rewrite (proj2 (Nat.ltb_lt _ _) Hslt), (proj2 (Nat.eqb_neq _ _) Hsvs).
      cbn [map concat app nat_in_list existsb orb negb andb].
      set (a1 := mk_wa [] [] (wpr a) (wt a) (set_av (waw a) s) (clr_av (waf a) s) (wv a)).
      assert (Hlen1 : length (waw a1) = n) by (unfold a1; cbn [waw]; rewrite length_set_av'; exact Hlen).
      assert (Hkeep : forall a0 l0 a2 s0, wrun n vs a0 l0 = Some a2 -> forallb fb_st_okb l0 = true ->
        s0 < length (waw a0) -> nth s0 (waw a0) false = true -> nth s0 (waw a2) false = true).
      { clear. intros a0 l0. generalize dependent a0. induction l0 as [|y l0 IHl]; intros a0 a2 s0 Hrun Hk Hlt Hth.
        - injection Hrun as <-. exact Hth.
        - cbn [forallb] in Hk. apply andb_prop in Hk as [Hy Hl].
          cbn [wrun] in Hrun. destruct (wstep n vs a0 y) as [a'|] eqn:Es; [|discriminate].
          unfold fb_st_okb in Hy. apply orb_true_iff in Hy as [Hsc|Hsw].
          + assert (Ew : waw a' = waw a0).
            { destruct y; try discriminate Hsc; destruct r; try discriminate Hsc;
              cbn [wstep] in Es; destruct (nat_in_list _ _); try discriminate; injection Es as <-; reflexivity. }
            eapply IHl; [exact Hrun|exact Hl|rewrite Ew; exact Hlt|rewrite Ew; exact Hth].
          + destruct y; try discriminate Hsw; destruct r; try discriminate Hsw.
            cbn [wstep] in Es. destruct (slot_free n vs a0 s); [|discriminate]. injection Es as <-.
            eapply IHl; [exact Hrun|exact Hl|cbn [waw]; rewrite length_set_av'; exact Hlt|].
            cbn [waw]. rewrite fb_nth_set_av by exact Hlt. destruct (Nat.eqb s0 s); [reflexivity|exact Hth]. }
      destruct (IH a1 Hl eq_refl eq_refl Hpr Hlen1) as (a2 & E2 & Q2 & P2 & R2 & L2 & Aw2).
      exists a2. repeat split; [exact E2|exact Q2|exact P2|exact R2|exact L2|].
      cbn [written flat_map In]. intros s0 [<-|Hs0].
      * eapply Hkeep; [exact E2|exact Hl|rewrite Hlen1; exact Hslt|unfold a1; cbn [waw]; rewrite fb_nth_set_av by lia; rewrite Nat.eqb_refl; reflexivity].
      * exact (Aw2 s0 Hs0).
Qed.

Definition fb_wset (t : thread_sync) : Prop :=
  (forall s, In s (ts_w t) -> s <> vs) /\ ts_r t = [] /\ ts_m t = [] /\
  ts_f t = false /\ ts_fm t = false /\ ts_a t = [] /\ ts_e t = [] /\ ts_l t = false /\ qv vs t.

Lemma fb_stage_settle : forall l, forallb fb_st_okb l = true -> NoDup (written l) ->
  runs_to (sat vs) fb_wset l.
Proof.
  intros l Hl Hnd t0 Ht0.
  assert (Hrun : forall l0 t, forallb fb_st_okb l0 = true -> NoDup (written l0) ->
    fb_wset t -> (forall s, In s (ts_w t) -> ~ In s (written l0)) ->
    exists t', settle_run t l0 = Some t' /\ fb_wset t').
  { induction l0 as [|x l0 IH]; intros t Hx Hn Ht Hdj; [exists t; split; [reflexivity|exact Ht]|].
    cbn [forallb] in Hx. apply andb_prop in Hx as [H1 H2].
    unfold fb_st_okb in H1. apply orb_true_iff in H1 as [Hsc|Hsw].
    - assert (Ew : written (x :: l0) = written l0).
      { destruct x; try discriminate Hsc; destruct r; try discriminate Hsc; reflexivity. }
      rewrite Ew in Hn, Hdj.
      destruct x; try discriminate Hsc; destruct r; try discriminate Hsc; destruct t; cbn [settle_run settle_step];
        exact (IH _ H2 Hn Ht Hdj).
    - destruct x; try discriminate Hsw; destruct r; try discriminate Hsw.
      cbn [written flat_map] in Hn, Hdj. inversion Hn as [|? ? Hns Hn']; subst.
      destruct t as [w0 r0 m0 f0 fm0 a0 e0 l_ cp0 wg0 bk0].
      destruct Ht as (Hw & B & C & D & E & F & G & I0 & Q); cbn in Hw, B, C, D, E, F, G, I0, Q; subst.
      assert (Hnw : no_slot_of w0 [s] = true).
      { unfold no_slot_of. cbn [forallb andb]. rewrite andb_true_r.
        destruct (nat_in_list s w0) eqn:Ew; [|reflexivity].
        apply nat_in_list_true_iff in Ew. exfalso. exact (Hdj s Ew (or_introl eq_refl)). }
      cbn [settle_run settle_step no_slot_of]. rewrite Hnw. cbn [andb negb].
      apply IH; [exact H2|exact Hn'| |].
      + unfold fb_wset; cbn. repeat split; try assumption.
        intros s0 [<-|Hs0]; [apply nat_in_list_true_iff in Hsw; unfold vs; destruct Hsw as [->|[->|[]]]; lia|exact (Hw s0 Hs0)].
      + cbn [ts_w]. intros s0 [<-|Hs0]; [exact Hns|intros Hin; exact (Hdj s0 Hs0 (or_intror Hin))]. }
  apply (Hrun l t0 Hl Hnd).
  - destruct Ht0 as ((A & B & C & D & E & F & G & I0) & Q).
    unfold fb_wset. rewrite A. repeat split; try assumption. intros s [].
  - destruct Ht0 as ((A & _) & _). rewrite A. intros s [].
Qed.

Definition fb_inv (a : wa) : Prop :=
  wq a = [] /\ wps a = [] /\ wpr a = [] /\ length (waw a) = n.

Lemma fb_iter_run : forall bo tc k it p a,
  ref_okb' fb_ob AR 0 (fb_stage k) = true ->
  fb_acc0_okb AR (fb_acc0 k) = true ->
  fb_iss_okb AR (fb_iss k) = true ->
  epi_okb (fb_post k) = true ->
  fb_inv a ->
  exists a', wrun n vs a (wtr fb_rs bo tc it p (fb_block_body k)) = Some a' /\ fb_inv a'.
Proof.
  intros bo tc k it p a Hst Hacc Hiss Hpost (Hq & Hps & Hpr & Hlen).
  unfold ref_okb' in Hst. repeat rewrite andb_true_iff in Hst. destruct Hst as ((Hsb & Hnd) & Hcov).
  destruct (fb_stage_tr bo tc (fb_stage k) it (p ++ [0]) Hsb) as [Hst_ok Hst_wr].
  unfold fb_acc0_okb in Hacc. destruct (fb_acc0 k) eqn:Eacc; try discriminate Hacc.
  destruct op; try discriminate Hacc.
  unfold fb_iss_okb in Hiss. destruct (fb_iss k) eqn:Eiss; try discriminate Hiss.
  destruct op; try discriminate Hiss;
  repeat rewrite andb_true_iff in Hiss; destruct Hiss as (((Hda & Hdb) & Hne) & Hgr);
  unfold op_ref_okb in Hda, Hdb;
  apply andb_prop in Hda as [Hda0 Hda1]; apply andb_prop in Hdb as [Hdb0 Hdb1];
  apply Nat.eqb_eq in Hda0, Hdb0; apply nat_in_list_true_iff in Hda1, Hdb1;
  apply negb_true_iff, Nat.eqb_neq in Hne;
  destruct desc_a as [? ba sa0], desc_b as [? bb sb0]; cbn in Hda0, Hdb0, Hda1, Hdb1, Hne; subst;
  unfold fb_block_body, s_fence, sbar, s_wf, s_commit, s_wait;
  unfold wtr at 1; cbn [stmt_trace lower_nvvm_op flat_map map app];
  rewrite Eacc, Eiss; cbn [stmt_trace lower_nvvm_op flat_map map app];
  change (stmt_trace T128 bo tc (wcfg fb_rs) [0] false) with (wtr fb_rs bo tc);
  unfold wfen, wbar, threads_sum; cbn [fold_right T128 Nat.add app];
  assert (Ea : acc_slot_index (wcfg fb_rs) {| ssr_ptr_ssa := ssr_ptr_ssa; ssr_buf := ba; ssr_stage := 0 |} it = ba)
    by (cbn; unfold rs_slot_index; cbn; lia);
  assert (Eb : acc_slot_index (wcfg fb_rs) {| ssr_ptr_ssa := ssr_ptr_ssa0; ssr_buf := bb; ssr_stage := 0 |} it = bb)
    by (cbn; unfold rs_slot_index; cbn; lia);
  rewrite Ea, Eb;
  rewrite wrun_app;
  destruct (fb_stage_run _ a Hst_ok Hq Hps Hpr Hlen) as (a1 & R1 & Q1 & P1 & R1' & L1 & Aw1);
  rewrite R1;
  (* wfen + wbar + acc0 + wf *)
  cbn [wrun wstep Nat.eqb andb]; unfold wregs; rewrite Q1, P1, R1'; cbn [wrun wstep map concat app nat_in_list existsb orb wq wps wpr wt waw waf wv];
  (* Issue *)
  assert (Hba_aw : nth ba (waw a1) false = true) by
    (apply Aw1; rewrite Hst_wr; apply nat_in_list_true_iff; exact (proj1 (forallb_forall _ _) Hcov ba Hda1));
  assert (Hbb_aw : nth bb (waw a1) false = true) by
    (apply Aw1; rewrite Hst_wr; apply nat_in_list_true_iff; exact (proj1 (forallb_forall _ _) Hcov bb Hdb1));
  destruct Hda1 as [<-|[<-|[]]]; destruct Hdb1 as [<-|[<-|[]]]; try contradiction;
    unfold slot_iss, n, vs in *; cbn [forallb andb negb nat_in_list existsb orb Nat.ltb Nat.leb Nat.eqb nodupb];
    rewrite Hba_aw, Hbb_aw; cbn [forallb andb negb nat_in_list existsb orb Nat.ltb Nat.leb wrun wstep length Nat.sub skipn app wq wps wpr wt waw waf wv];
    rewrite wrun_app;
    (set (a3 := mk_wa [] [] [] [] (waw a1) (waw a1)
                 (match wv a1 with Some (g, _, _) => Some (g, true, false) | None => None end));
     assert (Hsc3 : forall l0, forallb is_sc0 l0 = true -> exists t', wrun 3 2 a3 l0 = Some (wset a3 t'))
       by (intros l0 Hl0; apply (sc0_run 3 2 l0 a3 Hl0); reflexivity);
     destruct (Hsc3 _ (epi_tr fb_rs [] bo tc _ it (((((((((p ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [0]) Hpost)) as (t4 & R4);
     rewrite R4; cbn [wrun wstep wset wq wps wpr waw waf wv Nat.eqb andb];
     eexists; split; [reflexivity|unfold fb_inv; cbn; repeat split; try reflexivity; exact L1]).
Qed.

Lemma fb_iter_settle : forall bo tc k it p,
  ref_okb' fb_ob AR 0 (fb_stage k) = true ->
  fb_acc0_okb AR (fb_acc0 k) = true ->
  fb_iss_okb AR (fb_iss k) = true ->
  epi_okb (fb_post k) = true ->
  runs_to (sat vs) (sat vs) (wtr fb_rs bo tc it p (fb_block_body k)).
Proof.
  intros bo tc k it p Hst Hacc Hiss Hpost.
  unfold ref_okb' in Hst. repeat rewrite andb_true_iff in Hst. destruct Hst as ((Hsb & Hnd) & _).
  destruct (fb_stage_tr bo tc (fb_stage k) it (p ++ [0]) Hsb) as [Hst_ok Hst_wr].
  unfold fb_acc0_okb in Hacc. destruct (fb_acc0 k) eqn:Eacc; try discriminate Hacc.
  destruct op; try discriminate Hacc.
  unfold fb_iss_okb in Hiss. destruct (fb_iss k) eqn:Eiss; try discriminate Hiss.
  destruct op; try discriminate Hiss;
  (unfold fb_block_body, s_fence, sbar, s_wf, s_commit, s_wait;
   unfold wtr at 1; cbn [stmt_trace lower_nvvm_op flat_map map app];
   rewrite Eacc, Eiss; cbn [stmt_trace lower_nvvm_op flat_map map app];
   change (stmt_trace T128 bo tc (wcfg fb_rs) [0] false) with (wtr fb_rs bo tc);
   unfold wfen, wbar, threads_sum; cbn [fold_right T128 Nat.add app];
   apply (runs_to_app _ fb_wset); [exact (fb_stage_settle _ Hst_ok (eq_ind_r (@NoDup slot_id) (nodupb_NoDup' _ Hnd) Hst_wr))|];
   change (ActFenceProxyAsync 0 false :: ActBarSync 0 [0] 128 :: ActScalarRegWrite 0 group :: ActWgmmaFence 0 ::
           ActWgmmaIssue 0 [acc_slot_index (wcfg fb_rs) desc_a it; acc_slot_index (wcfg fb_rs) desc_b it] [arr_reg_group acc] ::
           ActWgmmaCommit 0 :: ActWgmmaWait 0 0 :: ?X)
     with ([ActFenceProxyAsync 0 false; ActBarSync 0 [0] 128; ActScalarRegWrite 0 group; ActWgmmaFence 0;
            ActWgmmaIssue 0 [acc_slot_index (wcfg fb_rs) desc_a it; acc_slot_index (wcfg fb_rs) desc_b it] [arr_reg_group acc];
            ActWgmmaCommit 0; ActWgmmaWait 0 0] ++ X);
   apply (runs_to_app _ (qv vs));
   [intros t0 (Hw & B & C & D & E & F & G & I0 & Q);
    destruct t0; cbn in *; subst;
    eexists; split; [reflexivity|];
    unfold qv, gq_wait, gq_commit, gq_issue; cbn [PtxEpochBridge.ts_wg fst snd];
    rewrite Nat.sub_0_r, skipn_all; intros s [[]|[]]
   |apply (runs_to_app _ (qv vs)); [exact (sc0s_settle _ (qv vs) (epi_tr fb_rs [] bo tc _ it (((((((((p ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [0]) Hpost))|exact (bar_settle vs)]]).
Qed.

Theorem fb_one_role : forall k, fb_okb AR k = true ->
  forall bo tc, bridge_safe (wst0 n) (solo (fb_trace bo tc k)) /\ thread_settled (fb_trace bo tc k).
Proof.
  intros k Hk bo tc.
  unfold fb_okb in Hk. repeat rewrite andb_true_iff in Hk.
  destruct Hk as (((((Hini & Hst) & Hacc) & Hiss) & Hpost) & Hsto).
  unfold fb_trace, fb_prog.
  change (stmt_trace T128 bo tc (wcfg fb_rs) [0] false) with (wtr fb_rs bo tc).
  unfold wtr at 1. cbn [stmt_trace app]. rewrite ?Nat.sub_0_r.
  change (stmt_trace T128 bo tc (wcfg fb_rs) [0] false) with (wtr fb_rs bo tc).
  split.
  - apply (wrun_bridge_safe n vs fb_vs_lt). rewrite wrun_app.
    destruct (sc0_run n vs _ (wa0 n) (sc_tr fb_rs [] bo tc _ 0 [0] Hini) eq_refl) as (t1 & R1).
    rewrite R1.
    assert (Hi : fb_inv (wset (wa0 n) t1)) by (unfold fb_inv, wset, wa0; cbn; repeat split; reflexivity).
    destruct (bo [1]); [|cbn; discriminate].
    rewrite wrun_app.
    assert (Hloop : forall l a, fb_inv a -> exists a', wrun n vs a (concat (map (fun it => wtr fb_rs bo tc it ([1; 0; 0; it]) (fb_block_body k)) l)) = Some a' /\ fb_inv a').
    { induction l as [|it l IH]; intros a Ha; [exists a; split; [reflexivity|exact Ha]|].
      cbn [map concat]. rewrite wrun_app.
      destruct (fb_iter_run bo tc k it [1; 0; 0; it] a Hst Hacc Hiss Hpost Ha) as (a1 & E1 & Ha1). rewrite E1.
      exact (IH a1 Ha1). }
    destruct (Hloop (seq 0 (tc [1; 0; 0])) _ Hi) as (a2 & R2 & Ha2). rewrite R2.
    destruct Ha2 as (Hq2 & Hps2 & Hpr2 & _).
    assert (Hwregs : wregs a2 = []) by (unfold wregs; rewrite Hq2, Hpr2; reflexivity).
    destruct (sc0_run n vs _ a2 (sc_tr fb_rs [] bo tc _ 0 [1; 0; 1] Hsto) Hwregs) as (t3 & R3).
    rewrite R3. discriminate.
  - unfold thread_settled.
    unfold wtr at 1. cbn [stmt_trace app]. rewrite ?Nat.sub_0_r.
    change (stmt_trace T128 bo tc (wcfg fb_rs) [0] false) with (wtr fb_rs bo tc).
    destruct (bo [1]).
    + assert (Hrun : runs_to (sat vs) (sat vs)
        (wtr fb_rs bo tc 0 [0] (fb_init k) ++
         concat (map (fun it => wtr fb_rs bo tc it [1; 0; 0; it] (fb_block_body k)) (seq 0 (tc [1; 0; 0]))) ++
         wtr fb_rs bo tc 0 [1; 0; 1] (fb_store k))).
      { apply (runs_to_app _ (sat vs)); [exact (sc0s_settle _ (sat vs) (sc_tr fb_rs [] bo tc _ 0 [0] Hini))|].
        apply (runs_to_app _ (sat vs)).
        - induction (seq 0 (tc [1; 0; 0])) as [|it l IH]; [intros t0 Ht0; exists t0; split; [reflexivity|exact Ht0]|].
          cbn [map concat]. exact (runs_to_app _ (sat vs) _ _ _ (fb_iter_settle bo tc k it [1; 0; 0; it] Hst Hacc Hiss Hpost) IH).
        - exact (sc0s_settle _ (sat vs) (sc_tr fb_rs [] bo tc _ 0 [1; 0; 1] Hsto)). }
      destruct (Hrun thread_sync0 (sat0 vs)) as (t' & E & _). rewrite E. discriminate.
    + rewrite app_nil_r.
      destruct (sc0s_settle _ (sat vs) (sc_tr fb_rs [] bo tc _ 0 [0] Hini) thread_sync0 (sat0 vs)) as (t' & E & _).
      rewrite E. discriminate.
Qed.
End FbSound.

(** ** Part 2: Concrete FP8 E4M3 blockwise-scaled GEMM term *)
Record fbc : Type := mk_fbc {
  fbc_a : nat; fbc_b : nat; fbc_s : nat; fbc_c : nat; fbc_rows : nat;
  fbc_aty : normalized_type; fbc_bty : normalized_type; fbc_sty : normalized_type; fbc_cty : normalized_type;
  fbc_atext : string; fbc_btext : string; fbc_stext : string; fbc_ctext : string;
  fbc_blocks : nat;
  fbc_first : nat }.

Definition fbc_group (c : fbc) : nat := fbc_first c.
Definition fbc_k (c : fbc) : nat := 32 * fbc_blocks c.

Definition f8t : normalized_type := NormalizedFloating Float8E4M3FN.
Definition i8t : normalized_type := NormalizedInteger 8 Signless.

Definition fbc_elem_format (ty : normalized_type) : floating_format :=
  match ty with
  | NormalizedFloatingMemref Float8E5M2 _ _ _ => Float8E5M2
  | _ => Float8E4M3FN
  end.

Definition fbc_ptx_fmt (f : floating_format) : string :=
  match f with
  | Float8E5M2 => "e5m2"%string
  | _ => "e4m3"%string
  end.

Definition fbc_a_fmt (c : fbc) : floating_format := fbc_elem_format (fbc_aty c).
Definition fbc_b_fmt (c : fbc) : floating_format := fbc_elem_format (fbc_bty c).

Record fbinit : Type := mk_fbinit {
  fbi_c0 : nat; fbi_c8_i32 : nat; fbi_c16_i32 : nat; fbi_c24_i32 : nat; fbi_zero_i8 : nat;
  fbi_fz : nat; fbi_rows_nz : nat; fbi_blocks : nat;
  fbi_t8 : nat; fbi_l8x4 : nat; fbi_aoff : nat; fbi_tid_lt64 : nat;
  fbi_arow_in : list nat; fbi_arow_base : list nat; fbi_brow_base : nat;
  fbi_base_row : nat; fbi_base_col : nat }.

Definition gen_fbinit (c : fbc) : M fbinit :=
  c0 <- kidx 0 ;;
  c8_i32 <- kconst i32t 8 ;; c16_i32 <- kconst i32t 16 ;; c24_i32 <- kconst i32t 24 ;;
  zero_i8 <- kconst i8t 0 ;; fz <- kf32z ;;
  rows_nz <- cmp Ne idx (fbc_rows c) c0 ;;
  cblocks <- kidx (fbc_blocks c) ;;
  tid <- gpuid "gpu.thread_id" ;;
  (* SW32 byte offset [aoff] for 64 x 32B (A) and 8 x 32B (B) *)
  t8 <- imm "arith.divui" tid 8 ;; l8 <- imm "arith.remui" tid 8 ;; l4 <- imm "arith.remui" tid 4 ;;
  k4 <- imm "arith.divui" l8 4 ;; t8b <- imm "arith.divui" t8 4 ;; t8s <- imm "arith.remui" t8b 2 ;;
  ach <- ib "arith.xori" k4 t8s ;; acw <- imm "arith.muli" ach 4 ;; ar8 <- imm "arith.muli" t8 8 ;;
  aw0 <- ib "arith.addi" ar8 acw ;; aw <- ib "arith.addi" aw0 l4 ;; awb <- imm "arith.muli" aw 4 ;;
  aoff <- icast awb i64t ;;
  l8x4 <- imm "arith.muli" l8 4 ;;
  tid_lt64 <- cmpimm ULt tid 64 ;;
  ar <- mmap (fun q =>
    arow <- imm "arith.addi" t8 (16 * q) ;;
    ain <- cmp ULt idx arow (fbc_rows c) ;;
    ab <- imm "arith.muli" arow (fbc_k c) ;;
    ret (ain, ab)) (seq 0 4) ;;
  b_row <- sel idx tid_lt64 t8 c0 ;;
  brow_base <- imm "arith.muli" b_row (fbc_k c) ;;
  (* Output lane mapping: base_row = 16*(tid/32) + (tid mod 32)/4, base_col = 2*((tid mod 32) mod 4) *)
  lane <- imm "arith.remui" tid 32 ;; warp <- imm "arith.divui" tid 32 ;;
  g <- imm "arith.divui" lane 4 ;; q <- imm "arith.remui" lane 4 ;;
  w16 <- imm "arith.muli" warp 16 ;; base_row <- ib "arith.addi" w16 g ;;
  base_col <- imm "arith.muli" q 2 ;;
  ret (mk_fbinit c0 c8_i32 c16_i32 c24_i32 zero_i8 fz rows_nz cblocks
         t8 l8x4 aoff tid_lt64 (map fst ar) (map snd ar) brow_base base_row base_col).

Definition gen_fp8_byte_ty (ft : normalized_type) (iv : fbinit) (view : nat) (vty : normalized_type) (inside ix : nat) : M nat :=
  sx <- sel idx inside ix (fbi_c0 iv) ;;
  f <- op1 "memref.load" ft [(view, vty); (sx, idx)] [] ;;
  b0 <- op1 "arith.bitcast" i8t [(f, ft)] [] ;;
  b <- sel i8t inside b0 (fbi_zero_i8 iv) ;;
  op1 "arith.extui" i32t [(b, i8t)] [].

Definition gen_fp8_byte := gen_fp8_byte_ty f8t.

Definition gen_fp8_word_ty (ft : normalized_type) (iv : fbinit) (view : nat) (vty : normalized_type) (inside base : nat) : M nat :=
  b0 <- gen_fp8_byte_ty ft iv view vty inside base ;;
  i1 <- imm "arith.addi" base 1 ;; b1 <- gen_fp8_byte_ty ft iv view vty inside i1 ;;
  i2 <- imm "arith.addi" base 2 ;; b2 <- gen_fp8_byte_ty ft iv view vty inside i2 ;;
  i3 <- imm "arith.addi" base 3 ;; b3 <- gen_fp8_byte_ty ft iv view vty inside i3 ;;
  s1 <- bin "arith.shli" i32t b1 (fbi_c8_i32 iv) ;;
  o1 <- bin "arith.ori" i32t b0 s1 ;;
  s2 <- bin "arith.shli" i32t b2 (fbi_c16_i32 iv) ;;
  o2 <- bin "arith.ori" i32t o1 s2 ;;
  s3 <- bin "arith.shli" i32t b3 (fbi_c24_i32 iv) ;;
  bin "arith.ori" i32t o2 s3.

Definition gen_fp8_word := gen_fp8_word_ty f8t.

Definition gen_fb_store_words (iv : fbinit) (buf : nat) (ws : list nat) : M async_mlir_stmt :=
  tg <- tagq ;;
  let lines := map (fun qv => (snd qv, sline (fbi_aoff iv) (fst qv))) (combine (seq 0 (List.length ws)) ws) in
  ret (match lines with
       | [] => AsyncSkip
       | l0 :: ls => AsyncNvvm (NvvmSmemStoreN tg (mk_smem_slot_ref buf 0) l0 ls)
       end).

Definition gen_fb_stage (c : fbc) (iv : fbinit) (blk : nat) : M async_mlir_stmt :=
  let fat := NormalizedFloating (fbc_a_fmt c) in
  let fbt := NormalizedFloating (fbc_b_fmt c) in
  r <- region (
    kbase <- imm "arith.muli" blk 32 ;;
    koff <- ib "arith.addi" kbase (fbi_l8x4 iv) ;;
    aws <- mmap (fun q =>
      base <- ib "arith.addi" (nth q (fbi_arow_base iv) 0) koff ;;
      gen_fp8_word_ty fat iv (fbc_a c) (fbc_aty c) (nth q (fbi_arow_in iv) 0) base) (seq 0 4) ;;
    bbase <- ib "arith.addi" (fbi_brow_base iv) koff ;;
    bw <- gen_fp8_word_ty fbt iv (fbc_b c) (fbc_bty c) (fbi_tid_lt64 iv) bbase ;;
    sta <- gen_fb_store_words iv 0 aws ;;
    stb <- gen_fb_store_words iv 1 [bw] ;;
    emit sta ;;; emit stb) ;;
  ret (snd r).

Definition gen_fb_store_out (c : fbc) (iv : fbinit) (outs : list nat) : M unit :=
  let coords := [(0, 0); (0, 1); (8, 0); (8, 1)] in
  mfor 4 (fun i =>
    let '(dr, dc) := nth i coords (0, 0) in
    r <- imm "arith.addi" (fbi_base_row iv) dr ;;
    cl <- imm "arith.addi" (fbi_base_col iv) dc ;;
    ok <- cmp ULt idx r (fbc_rows c) ;;
    o <- imm "arith.muli" r 8 ;;
    ix <- ib "arith.addi" o cl ;;
    emit (AsyncLocalIf (vreg ok)
            (AsyncPrim (mkp "memref.store" [(nth i outs 0, f32t); (fbc_c c, fbc_cty c); (ix, idx)] [] [])))).

Definition gen_fbkernel (c : fbc) : M fbkernel :=
  ini <- region (gen_fbinit c) ;;
  let iv := fst ini in
  blk <- fresh ;;
  acc_args <- mmap (fun _ => fresh) (seq 0 4) ;;
  acc_outs <- mmap (fun _ => fresh) (seq 0 4) ;;
  stg <- gen_fb_stage c iv blk ;;
  dzero <- fresh ;; dres <- fresh ;;
  let acc0 := AsyncNvvm (NvvmWgmmaAccZero (vreg dzero) 8 (fbc_group c)) in
  let fa := fbc_a_fmt c in
  let fb := fbc_b_fmt c in
  let acc_ref := mk_acc_reg_ref_raw (vreg dres) (vreg dzero) (fbc_group c) in
  let iss := AsyncNvvm (
    match fa, fb with
    | Float8E4M3FN, Float8E4M3FN =>
        NvvmWgmmaMmaAsyncFp8 acc_ref (mk_wgmma_desc_ref 0 0) (mk_wgmma_desc_ref 1 0) 64 8 32 1%Z 1%Z 1%Z
    | _, _ =>
        NvvmWgmmaMmaAsyncFp8Fmt (fbc_ptx_fmt fa) (fbc_ptx_fmt fb)
          acc_ref (mk_wgmma_desc_ref 0 0) (mk_wgmma_desc_ref 1 0) 64 8 32 1%Z 1%Z 1%Z
    end) in
  post <- region (
    ds <- mmap (fun _ => fresh) (seq 0 4) ;;
    (match ds with
     | [] => ret Datatypes.tt
     | d0 :: dr => emit (AsyncNvvm (NvvmWgmmaAccRead (vreg dres) 8 (fbc_group c) d0 dr))
     end) ;;;
    scale <- op1 "memref.load" f32t [(fbc_s c, fbc_sty c); (blk, idx)] [] ;;
    mmap (fun da =>
      scaled <- bin "arith.mulf" f32t (fst da) scale ;;
      bin "arith.addf" f32t (snd da) scaled) (combine ds acc_args)) ;;
  let acc_nxs := fst post in
  let bargs :=
    map (fun t => LaAcc (fst (fst t)) (fbi_fz iv) (snd (fst t)) (snd t) f32t)
        (combine (combine acc_args acc_nxs) acc_outs) in
  sto <- region (gen_fb_store_out c iv acc_outs) ;;
  ret (mk_fbkernel (snd ini) (vreg (fbi_rows_nz iv)) (vreg blk) (vreg (fbi_blocks iv)) bargs
         stg acc0 iss (snd post) (snd sto)).

Definition fb_kernel (c : fbc) : fbkernel := fst (gen_fbkernel c (mk_gst (S (fbc_first c)) [])).

(** ** Gate, theorem, and printed body *)
Definition fb_sig (c : fbc) : list (string * string) :=
  [(vreg (fbc_a c), fbc_atext c); (vreg (fbc_b c), fbc_btext c);
   (vreg (fbc_s c), fbc_stext c); (vreg (fbc_c c), fbc_ctext c);
   (vreg (fbc_rows c), "index")]%string.

Definition fb_uc (k : fbkernel) : list string := stmt_branch_conds (fb_prog k).

Definition fb_gate (c : fbc) (k : fbkernel) : bool :=
  wc_desc_okb fb_plan &&
  fb_okb [fbc_group c] k &&
  vk_ext_okb fb_rs wc_threads (fb_uc k) (fb_sig c) fb_plan (fb_prog k).

Theorem fb_gate_one_role : forall c k, fb_gate c k = true ->
  forall bo tc, bridge_safe (wst0 3) (solo (fb_trace bo tc k)) /\ thread_settled (fb_trace bo tc k).
Proof.
  intros c k H. unfold fb_gate in H. repeat rewrite andb_true_iff in H.
  destruct H as ((_ & Hok) & _). exact (fb_one_role [fbc_group c] k Hok).
Qed.

Definition fb_print_body (rp : normalized_primitive -> option string) (rt : normalized_type -> option string)
    (ind : string) (k : fbkernel) : string :=
  let prog := fb_prog k in
  ext_preamble fb_rs wc_threads fb_plan ind (ext_validator_prog prog) prog ++
  wc_desc_lines ind ++
  print_async_mlir_stmt_with (ext_kernel_hook rp rt fb_rs) None ind prog.
