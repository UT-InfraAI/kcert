(** * The one-role TMA-staged [wgmma] composite kernel as statements (KCert #1697, #1706 Wave 3, review 046 Option S)

    The statement form of the Option S TMA-staged TF32 [wgmma] GEMM kernel (review 046):
    - one warpgroup (role 0, 128 threads);
    - two disjoint operand stage sets [ob0] and [ob1] of depth 1 (4096-byte SW32 slots, uniform for descriptors),
      two TMA staging slots [sa] and [sb] of depth 1, a vote bank [vb] of depth 1, and one mbarrier [0] of depth 1;
    - per tile:
      - prologue: register setup + [tma_issue(0)] + [bar] + [try_wait(false)] + [read_round(0)] + [fence] + [bar]
        + [tma_issue(1)] + [store(ob0)] + [fence] + [bar];
      - chunk loop (for [tc >= 0] full chunks, unrolling two halves per chunk):
        - half 0: [wgmma(ob0)] + [try_wait(true)] + [read_round(1)] + [fence] + [wait 1] + [bar]
          + [tma_issue(2ch+2)] + [store(ob1)] + [fence] + [bar];
        - half 1: [wgmma(ob1)] + [try_wait(false)] + [read_round(2)] + [fence] + [wait 1] + [bar]
          + [tma_issue(2ch+3)] + [store(ob0)] + [fence] + [bar];
      - peeled last chunk:
        - half 0: [wgmma(ob0)] + [try_wait(true)] + [read_round(last)] + [fence] + [wait 1] + [bar]
          + [store(ob1)] + [fence] + [bar];
        - half 1: [wgmma(ob1)];
      - fin: [wait 0] + [vote_store] + [bar] + [vote_read] + [epilogue] + [bar].

    For every branch and trip-count oracle, a checked kernel's action list is accepted by the epoch monitor in every
    schedule (wherever the TMA completions fall, via [wrun2_bridge_safe] of AsyncWgmmaTmaOneRole.v) and is settled
    between the role's threads ([wtm_gate_one_role]). *)
From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncProjection AsyncEpochBridge
  AsyncRingOneRole AsyncSchedBlock AsyncOpConsistency AsyncPrimGuard AsyncKernelExt AsyncVxKernel
  AsyncWgmmaOneRole AsyncWgmmaKernel AsyncWgmmaTmaOneRole.
Import ListNotations.
Open Scope list_scope.

(** ** Part 1: The abstract Option S TMA tile program *)
Section WgTmaProgram.
Variable n : nat.
Variable vs sa sb : slot_id.
Hypothesis Hvs : vs < n.
Hypothesis Hsa : sa < n.
Hypothesis Hsb : sb < n.
Hypothesis Hsav : sa <> vs.
Hypothesis Hsbv : sb <> vs.
Hypothesis Hsab : sa <> sb.
Variables ob0 ob1 : list slot_id.
Hypothesis Hnd0 : NoDup ob0.
Hypothesis Hnd1 : NoDup ob1.
Hypothesis Hob0 : forall s, In s ob0 -> s < n /\ s <> vs /\ stg sa sb s = false.
Hypothesis Hob1 : forall s, In s ob1 -> s < n /\ s <> vs /\ stg sa sb s = false.
Hypothesis Hdisj : forall s, In s ob0 -> ~ In s ob1.
Variable AR : list reg_id.

Definition tma_iss_acts : list epoch_action :=
  [ActMbarExpectTx 0 0 2 true; ActMbarTmaIssue 0 0 [sa]; ActMbarTmaIssue 0 0 [sb]].

Definition rd_okb (x : epoch_action) : bool :=
  is_scx AR x || match x with ActGenericRead 0 s => stg sa sb s | _ => false end.

Definition st_okb (ob : list slot_id) (x : epoch_action) : bool :=
  is_scx AR x || match x with ActGenericWrite 0 s => nat_in_list s ob | _ => false end.

Definition wiss_okb (ob : list slot_id) (x : epoch_action) : bool :=
  match x with
  | ActWgmmaIssue 0 ss regs =>
      negb (is_nil ss) && nodupb ss && forallb (fun s => nat_in_list s ob) ss &&
      forallb (fun r => nat_in_list r AR) regs
  | _ => false
  end.

Record wtma_chunk : Type := mk_wtma_chunk {
  wtc_h0_iss : list epoch_action;
  wtc_h0_rd : list epoch_action;
  wtc_h0_tpre : list epoch_action;
  wtc_h0_st : list epoch_action;
  wtc_h1_iss : list epoch_action;
  wtc_h1_rd : list epoch_action;
  wtc_h1_tpre : list epoch_action;
  wtc_h1_st : list epoch_action
}.

Record wtma_tile : Type := mk_wtma_tile {
  wtt_pre : list epoch_action;
  wtt_rd0 : list epoch_action;
  wtt_tpre1 : list epoch_action;
  wtt_st0 : list epoch_action;
  wtt_chunks : list wtma_chunk;
  wtt_lh0_iss : list epoch_action;
  wtt_lh0_rd : list epoch_action;
  wtt_lh0_st : list epoch_action;
  wtt_lh1_iss : list epoch_action;
  wtt_epi : list epoch_action
}.

Definition wtma_chunk_ok (c : wtma_chunk) : Prop :=
  forallb (wiss_okb ob0) (wtc_h0_iss c) = true /\
  forallb rd_okb (wtc_h0_rd c) = true /\
  forallb (is_scx AR) (wtc_h0_tpre c) = true /\
  (forallb (st_okb ob1) (wtc_h0_st c) = true /\ NoDup (written (wtc_h0_st c)) /\ incl ob1 (written (wtc_h0_st c))) /\
  forallb (wiss_okb ob1) (wtc_h1_iss c) = true /\
  forallb rd_okb (wtc_h1_rd c) = true /\
  forallb (is_scx AR) (wtc_h1_tpre c) = true /\
  (forallb (st_okb ob0) (wtc_h1_st c) = true /\ NoDup (written (wtc_h1_st c)) /\ incl ob0 (written (wtc_h1_st c))).

Definition wtma_tile_ok (t : wtma_tile) : Prop :=
  forallb is_sc0 (wtt_pre t) = true /\
  forallb rd_okb (wtt_rd0 t) = true /\
  forallb (is_scx AR) (wtt_tpre1 t) = true /\
  (forallb (st_okb ob0) (wtt_st0 t) = true /\ NoDup (written (wtt_st0 t)) /\ incl ob0 (written (wtt_st0 t))) /\
  Forall wtma_chunk_ok (wtt_chunks t) /\
  forallb (wiss_okb ob0) (wtt_lh0_iss t) = true /\
  forallb rd_okb (wtt_lh0_rd t) = true /\
  (forallb (st_okb ob1) (wtt_lh0_st t) = true /\ NoDup (written (wtt_lh0_st t)) /\ incl ob1 (written (wtt_lh0_st t))) /\
  forallb (wiss_okb ob1) (wtt_lh1_iss t) = true /\
  forallb is_sc0 (wtt_epi t) = true.

Definition wtma_chunk_acts (c : wtma_chunk) : list epoch_action :=
  [ActWgmmaFence 0] ++ wtc_h0_iss c ++ [ActWgmmaCommit 0; ActMbarTryWait 0 0 true false] ++
  wtc_h0_rd c ++ [wfen; ActWgmmaWait 0 1; wbar] ++ wtc_h0_tpre c ++ tma_iss_acts ++
  wtc_h0_st c ++ [wfen; wbar] ++
  [ActWgmmaFence 0] ++ wtc_h1_iss c ++ [ActWgmmaCommit 0; ActMbarTryWait 0 0 false false] ++
  wtc_h1_rd c ++ [wfen; ActWgmmaWait 0 1; wbar] ++ wtc_h1_tpre c ++ tma_iss_acts ++
  wtc_h1_st c ++ [wfen; wbar].

Definition wtma_tile_acts (t : wtma_tile) (g : nat) : list epoch_action :=
  wtt_pre t ++ tma_iss_acts ++ [wbar; ActMbarTryWait 0 0 false false] ++
  wtt_rd0 t ++ [wfen; wbar] ++ wtt_tpre1 t ++ tma_iss_acts ++
  wtt_st0 t ++ [wfen; wbar] ++
  concat (map wtma_chunk_acts (wtt_chunks t)) ++
  [ActWgmmaFence 0] ++ wtt_lh0_iss t ++ [ActWgmmaCommit 0; ActMbarTryWait 0 0 true false] ++
  wtt_lh0_rd t ++ [wfen; ActWgmmaWait 0 1; wbar] ++ wtt_lh0_st t ++ [wfen; wbar] ++
  [ActWgmmaFence 0] ++ wtt_lh1_iss t ++ [ActWgmmaCommit 0] ++
  [ActWgmmaWait 0 0; ActVoteStore 0 vs 4 g false; wbar; ActVoteRead 0 vs 4 g] ++
  wtt_epi t ++ [wbar].

Definition wtma_prog (pre : list epoch_action) (ts : list wtma_tile) : list epoch_action :=
  pre ++ [ActMbarInit 0 0 1; ActFenceMbarInit 0; wbar] ++
  concat (map (fun p => wtma_tile_acts (snd p) (fst p)) (combine (seq 0 (length ts)) ts)).

(** *** Abstract-machine acceptance ([wrun2]) *)
Notation wrun2' := (wrun2 n vs sa sb).
Notation wstep2' := (wstep2 n vs sa sb).
Notation wa2_0' := (wa2_0 n).

Lemma wset2_sc0 : forall l a, forallb is_sc0 l = true -> wregs (x1 a) = [] ->
  exists t', wrun2' a l = Some (mk_wa2 (wset (x1 a) t') (xm a) (xu a)).
Proof.
  induction l as [|x l IH]; intros a Hl Hr.
  - destruct a as [[? ? ? ? ? ? ?] ? ?]. eexists; reflexivity.
  - cbn [forallb] in Hl. apply andb_prop in Hl as [Hx Hl].
    assert (Ex : exists t1, wstep2' a x = Some (mk_wa2 (wset (x1 a) t1) (xm a) (xu a))).
    { destruct a as [[? ? ? ? ? ? ?] ? ?].
      destruct x; try discriminate; destruct r; try discriminate; cbn [wstep2 wstep lift2]; rewrite Hr; cbn;
        eexists; reflexivity. }
    destruct Ex as [t1 Ex]. cbn [wrun2]. rewrite Ex.
    destruct (IH (mk_wa2 (wset (x1 a) t1) (xm a) (xu a)) Hl Hr) as [t2 R2]. exists t2. exact R2.
Qed.

Lemma wset2_scx : forall l a, forallb (is_scx AR) l = true ->
  (forall r, In r (wregs (x1 a)) -> In r AR) ->
  exists t', wrun2' a l = Some (mk_wa2 (wset (x1 a) t') (xm a) (xu a)).
Proof.
  induction l as [|x l IH]; intros a Hl Hr.
  - destruct a as [[? ? ? ? ? ? ?] ? ?]. eexists; reflexivity.
  - cbn [forallb] in Hl. apply andb_prop in Hl as [Hx Hl].
    assert (Ex : exists t1, wstep2' a x = Some (mk_wa2 (wset (x1 a) t1) (xm a) (xu a))).
    { destruct a as [[? ? ? ? ? ? ?] ? ?].
      destruct x; try discriminate; destruct r; try discriminate; cbn [wstep2 wstep lift2];
      destruct (nat_in_list reg (wregs _)) eqn:E;
        try (apply nat_in_list_true_iff in E; apply Hr in E; apply nat_in_list_true_iff in E; cbn [is_scx] in Hx; rewrite E in Hx; discriminate);
        eexists; reflexivity. }
    destruct Ex as [t1 Ex]. cbn [wrun2]. rewrite Ex.
    destruct (IH (mk_wa2 (wset (x1 a) t1) (xm a) (xu a)) Hl Hr) as [t2 R2]. exists t2. exact R2.
Qed.

Lemma wset2_rd : forall l a q, forallb rd_okb l = true -> xm a = MIdle q true ->
  (forall r, In r (wregs (x1 a)) -> In r AR) ->
  exists t' u', wrun2' a l = Some (mk_wa2 (wset (x1 a) t') (MIdle q true) u').
Proof.
  induction l as [|x l IH]; intros a q Hl Hm Hr.
  - destruct a as [[? ? ? ? ? ? ?] m u]; cbn in Hm; subst; eexists _, _; reflexivity.
  - cbn [forallb] in Hl. apply andb_prop in Hl as [Hx Hl]. unfold rd_okb in Hx.
    apply orb_true_iff in Hx as [Hx|Hx].
    + assert (Ex : exists t1, wstep2' a x = Some (mk_wa2 (wset (x1 a) t1) (MIdle q true) (xu a))).
      { destruct (wset2_scx [x] a (ltac:(cbn; rewrite Hx; reflexivity)) Hr) as [t1 R1].
        cbn [wrun2] in R1. destruct (wstep2' a x) eqn:E; [|discriminate]. injection R1 as ->.
        rewrite Hm. exists t1. reflexivity. }
      destruct Ex as [t1 Ex]. cbn [wrun2]. rewrite Ex.
      destruct (IH (mk_wa2 (wset (x1 a) t1) (MIdle q true) (xu a)) q Hl eq_refl Hr) as (t2 & u2 & R2). exists t2, u2. exact R2.
    + destruct x; try discriminate. destruct r; try discriminate.
      cbn [wrun2 wstep2]. rewrite Hm, Hx.
      destruct (IH (mk_wa2 (x1 a) (MIdle q true) true) q Hl eq_refl Hr) as (t2 & u2 & R2).
      exists t2, u2. exact R2.
Qed.

Lemma wset2_tma_iss : forall a q rd, xm a = MIdle q rd -> xu a = false ->
  wrun2' a tma_iss_acts = Some (mk_wa2 (x1 a) (MLoad q 2) false).
Proof.
  intros [w m u] q rd Hm Hu. cbn in Hm, Hu. subst. unfold tma_iss_acts.
  cbn. rewrite !Nat.eqb_refl. cbn. rewrite !Nat.eqb_refl. reflexivity.
Qed.

Lemma wset2_fen : forall a,
  wstep2' a wfen = Some (mk_wa2 (mk_wa (wq (x1 a)) (wps (x1 a)) (wpr (x1 a)) (wt (x1 a)) (waw (x1 a)) (waw (x1 a)) (wv (x1 a))) (xm a) false).
Proof. intros [[? ? ? ? ? ? ?] ? ?]. reflexivity. Qed.

Lemma wset2_bar : forall a,
  wstep2' a wbar = Some (mk_wa2 (mk_wa (wq (x1 a)) (wps (x1 a)) (wpr (x1 a)) (wt (x1 a)) (waw (x1 a)) (waf (x1 a))
    (match wv (x1 a) with Some (g, _, _) => Some (g, true, false) | None => None end)) (xm a) (xu a)).
Proof. intros [[? ? ? ? ? ? ?] ? ?]. reflexivity. Qed.

Lemma wset2_wait : forall a k,
  wstep2' a (ActWgmmaWait 0 k) =
  Some (mk_wa2 (mk_wa (skipn (length (wq (x1 a)) - k) (wq (x1 a))) (wps (x1 a)) (wpr (x1 a)) (wt (x1 a)) (waw (x1 a)) (waf (x1 a)) (wv (x1 a))) (xm a) (xu a)).
Proof. intros [[? ? ? ? ? ? ?] ? ?]. reflexivity. Qed.

Lemma wset2_wgfence : forall a,
  wstep2' a (ActWgmmaFence 0) =
  Some (mk_wa2 (mk_wa (wq (x1 a)) (wps (x1 a)) (wpr (x1 a)) [] (waw (x1 a)) (waf (x1 a)) (wv (x1 a))) (xm a) (xu a)).
Proof. intros [[? ? ? ? ? ? ?] ? ?]. reflexivity. Qed.

Lemma wset2_commit : forall a,
  wstep2' a (ActWgmmaCommit 0) =
  Some (mk_wa2 (mk_wa (wq (x1 a) ++ [mk_wgmma_group (wps (x1 a)) (wpr (x1 a))]) [] [] (wt (x1 a)) (waw (x1 a)) (waf (x1 a)) (wv (x1 a))) (xm a) (xu a)).
Proof. intros [[? ? ? ? ? ? ?] ? ?]. reflexivity. Qed.

Lemma wrun2_one : forall a x, wrun2' a [x] = wstep2' a x.
Proof. intros a x. cbn [wrun2]. destruct (wstep2' a x); reflexivity. Qed.

Lemma wset2_trywait : forall a q, xm a = MLoad q 2 ->
  wstep2' a (ActMbarTryWait 0 0 q false) = Some (mk_wa2 (x1 a) (MIdle (negb q) true) (xu a)).
Proof. intros [w m u] q Hm. cbn in Hm; subst. destruct q; reflexivity. Qed.

Lemma wset2_st : forall ob l a,
  (forall s, In s ob -> s < n /\ s <> vs /\ stg sa sb s = false) ->
  (forall s, In s ob -> ~ In s (wgq_a (x1 a))) ->
  length (waw (x1 a)) = n ->
  forallb (st_okb ob) l = true ->
  (forall r, In r (wregs (x1 a)) -> In r AR) ->
  exists w' f' t',
    wrun2' a l = Some (mk_wa2 (mk_wa (wq (x1 a)) (wps (x1 a)) (wpr (x1 a)) t' w' f' (wv (x1 a))) (xm a) (xu a)) /\
    length w' = n /\ length f' = length (waf (x1 a)) /\
    (forall s, nth s (waw (x1 a)) false = true -> nth s w' false = true) /\
    (forall s, In s (written l) -> nth s w' false = true).
Proof.
  intros ob. induction l as [|x l IH]; intros a Hob Hq Lwa Hl Hr.
  - destruct a as [[? ? ? ? ? ? ?] ? ?]. exists waw, waf, wt.
    repeat split; auto.
  - cbn [forallb] in Hl. apply andb_prop in Hl as [Hx Hl]. unfold st_okb in Hx.
    apply orb_true_iff in Hx as [Hx|Hx].
    + assert (Ex : exists t1, wstep2' a x = Some (mk_wa2 (wset (x1 a) t1) (xm a) (xu a))).
      { destruct (wset2_scx [x] a (ltac:(cbn; rewrite Hx; reflexivity)) Hr) as [t1 R1].
        cbn [wrun2] in R1. destruct (wstep2' a x) eqn:E; [|discriminate]. injection R1 as ->.
        exists t1. reflexivity. }
      destruct Ex as [t1 Ex]. cbn [wrun2]. rewrite Ex.
      assert (Ew : written (x :: l) = written l) by (destruct x; try discriminate; destruct r; try discriminate; reflexivity).
      rewrite Ew.
      destruct (IH (mk_wa2 (wset (x1 a) t1) (xm a) (xu a)) Hob Hq Lwa Hl Hr) as (w' & f' & t' & R & Lw & Lf & Hw & Hin).
      exists w', f', t'. repeat split; assumption.
    + destruct x; try discriminate. destruct r; try discriminate.
      apply nat_in_list_true_iff in Hx. destruct (Hob s Hx) as (Hsn & Hsv & Hsg).
      assert (Hsf : slot_free n vs (x1 a) s = true).
      { unfold slot_free. apply andb_true_intro. split; [apply andb_true_intro; split|].
        - apply Nat.ltb_lt. exact Hsn.
        - apply negb_true_iff, Nat.eqb_neq. exact Hsv.
        - apply negb_true_iff. destruct (nat_in_list s (wgq_a (x1 a))) eqn:E; [|reflexivity].
          apply nat_in_list_true_iff in E. contradiction (Hq s Hx E). }
      cbn [wrun2 wstep2 wstep lift2]. rewrite Hsg, Hsf.
      set (a1 := mk_wa2 (mk_wa (wq (x1 a)) (wps (x1 a)) (wpr (x1 a)) (wt (x1 a))
                          (set_av (waw (x1 a)) s) (clr_av (waf (x1 a)) s) (wv (x1 a))) (xm a) (xu a)).
      assert (Lwa1 : length (waw (x1 a1)) = n) by (cbn; rewrite length_set_av'; exact Lwa).
      destruct (IH a1 Hob Hq Lwa1 Hl Hr) as (w' & f' & t' & R & Lw & Lf & Hw & Hin).
      exists w', f', t'. cbn [x1 wq wps wpr waw waf wv xm xu a1] in *.
      rewrite length_clr_av in Lf.
      repeat split; try assumption.
      * intros u Hu. apply Hw. apply nth_set_av. left. exact Hu.
      * intros u [<-|Hu].
        -- apply Hw. apply nth_set_av. right. split; [reflexivity|lia].
        -- exact (Hin u Hu).
Qed.

Lemma wset2_iss : forall ob l a,
  (forall s, In s ob -> s < n /\ s <> vs /\ stg sa sb s = false) ->
  (forall s, In s ob -> nth s (waw (x1 a)) false = true /\ nth s (waf (x1 a)) false = true) ->
  wt (x1 a) = [] ->
  forallb (wiss_okb ob) l = true ->
  (forall s, In s (wps (x1 a)) -> In s ob) ->
  (forall r, In r (wpr (x1 a)) -> In r AR) ->
  exists ps' pr',
    wrun2' a l = Some (mk_wa2 (mk_wa (wq (x1 a)) ps' pr' [] (waw (x1 a)) (waf (x1 a)) (wv (x1 a))) (xm a) (xu a)) /\
    (forall s, In s ps' -> In s ob) /\
    (forall r, In r pr' -> In r AR).
Proof.
  intros ob. induction l as [|x l IH]; intros a Hob Hwf Ht Hl Hps Hr.
  - destruct a as [[? ? ? t ? ? ?] ? ?]; cbn in Ht; subst. exists wps, wpr.
    repeat split; assumption.
  - cbn [forallb] in Hl. apply andb_prop in Hl as [Hx Hl]. unfold wiss_okb in Hx.
    destruct x; try discriminate. destruct r; try discriminate.
    repeat rewrite andb_true_iff in Hx. destruct Hx as (((Hne & Hnd) & Hin) & Har).
    assert (Hng : forallb (fun s => negb (stg sa sb s)) smem = true).
    { apply forallb_forall. intros s Hs. pose proof (proj1 (forallb_forall _ _) Hin s Hs) as E.
      apply nat_in_list_true_iff in E. rewrite (proj2 (proj2 (Hob s E))). reflexivity. }
    assert (Hchk : forallb (fun s => slot_iss n vs s && nth s (waw (x1 a)) false && nth s (waf (x1 a)) false) smem &&
                   nodupb smem && forallb (fun r => negb (nat_in_list r (wt (x1 a)))) regs = true).
    { rewrite Hnd, Ht. apply andb_true_intro. split; [apply andb_true_intro; split; [|reflexivity]|].
      - apply forallb_forall. intros s Hs.
        pose proof (proj1 (forallb_forall _ _) Hin s Hs) as E. apply nat_in_list_true_iff in E.
        destruct (Hob s E) as (Hsn & Hsv & _). destruct (Hwf s E) as [Hw Hf].
        unfold slot_iss. rewrite Hw, Hf.
        apply andb_true_intro. split; [apply andb_true_intro; split; [apply andb_true_intro; split|]|]; try reflexivity;
          [apply Nat.ltb_lt; exact Hsn | apply negb_true_iff, Nat.eqb_neq; exact Hsv].
      - apply forallb_forall. intros r _. reflexivity. }
    cbn [wrun2 wstep2 wstep lift2]. rewrite Hng, Hchk.
    set (a1 := mk_wa2 (mk_wa (wq (x1 a)) (smem ++ wps (x1 a)) (regs ++ wpr (x1 a)) (wt (x1 a)) (waw (x1 a)) (waf (x1 a)) (wv (x1 a))) (xm a) (xu a)).
    assert (Hps1 : forall s, In s (wps (x1 a1)) -> In s ob).
    { intros s Hs. cbn in Hs. apply in_app_or in Hs as [Hs|Hs]; [|exact (Hps s Hs)].
      apply nat_in_list_true_iff. exact (proj1 (forallb_forall _ _) Hin s Hs). }
    assert (Hr1 : forall r, In r (wpr (x1 a1)) -> In r AR).
    { intros r Hrin. cbn in Hrin. apply in_app_or in Hrin as [Hrin|Hrin]; [|exact (Hr r Hrin)].
      apply nat_in_list_true_iff. exact (proj1 (forallb_forall _ _) Har r Hrin). }
    destruct (IH a1 Hob Hwf Ht Hl Hps1 Hr1) as (ps' & pr' & R & Hps' & Hpr').
    exists ps', pr'. cbn [x1 wq waw waf wv xm xu a1] in *. exact (conj R (conj Hps' Hpr')).
Qed.

(** Tile start invariant. *)
Definition t2inv (g : nat) (a : wa2) : Prop :=
  wq (x1 a) = [] /\ wps (x1 a) = [] /\ wpr (x1 a) = [] /\
  length (waw (x1 a)) = n /\ length (waf (x1 a)) = n /\
  (exists rd, xm a = MIdle false rd) /\ xu a = false /\
  (wv (x1 a) = None \/ exists g', wv (x1 a) = Some (g', true, false) /\ g' < g).

(** Half-stage invariant: [ob_cur] is ready to issue, [ob_nxt] is disjoint and may be in flight (<= 1 group),
    and mbarrier 0 has a TMA load of parity [par] in flight. *)
Definition h2inv (g : nat) (par : bool) (ob_cur ob_nxt : list slot_id) (a : wa2) : Prop :=
  length (wq (x1 a)) <= 1 /\
  (forall gr, In gr (wq (x1 a)) -> (forall s, In s (wg_smem_slots gr) -> In s ob_nxt) /\ (forall r, In r (wg_regs gr) -> In r AR)) /\
  wps (x1 a) = [] /\ wpr (x1 a) = [] /\
  length (waw (x1 a)) = n /\ length (waf (x1 a)) = n /\
  (forall s, In s ob_cur -> nth s (waw (x1 a)) false = true /\ nth s (waf (x1 a)) false = true) /\
  xm a = MLoad par 2 /\ xu a = false /\
  (wv (x1 a) = None \/ exists g', wv (x1 a) = Some (g', true, false) /\ g' < g).

Lemma skipn_snoc_1 : forall (A : Type) (q : list A) (x : A),
  length q <= 1 -> skipn (length (q ++ [x]) - 1) (q ++ [x]) = [x].
Proof. intros A [|y [|z q]] x H; cbn in H |- *; try lia; reflexivity. Qed.

(** One half-step with a TMA re-issue: [h2inv g par ob_cur ob_nxt -> h2inv g (negb par) ob_nxt ob_cur]. *)
Lemma half_step_run : forall g par ob_cur ob_nxt iss rd tpre st a,
  (forall s, In s ob_cur -> s < n /\ s <> vs /\ stg sa sb s = false) ->
  (forall s, In s ob_nxt -> s < n /\ s <> vs /\ stg sa sb s = false) ->
  (forall s, In s ob_cur -> ~ In s ob_nxt) ->
  forallb (wiss_okb ob_cur) iss = true ->
  forallb rd_okb rd = true ->
  forallb (is_scx AR) tpre = true ->
  forallb (st_okb ob_nxt) st = true ->
  incl ob_nxt (written st) ->
  h2inv g par ob_cur ob_nxt a ->
  exists a',
    wrun2' a ([ActWgmmaFence 0] ++ iss ++ [ActWgmmaCommit 0; ActMbarTryWait 0 0 par false] ++
              rd ++ [wfen; ActWgmmaWait 0 1; wbar] ++ tpre ++ tma_iss_acts ++ st ++ [wfen; wbar]) = Some a' /\
    h2inv g (negb par) ob_nxt ob_cur a'.
Proof.
  intros g par ob_cur ob_nxt iss rd tpre st a Hc Hn Hd Hiss Hrd Htp Hst Hinc
    (Lqq & Hq & Hps & Hpr & Lw & Lf & Hcur & Hm & Hu & Hv).
  rewrite wrun2_app, wrun2_one, wset2_wgfence; cbv iota.
  set (a1 := mk_wa2 (mk_wa (wq (x1 a)) (wps (x1 a)) (wpr (x1 a)) [] (waw (x1 a)) (waf (x1 a)) (wv (x1 a))) (xm a) (xu a)).
  rewrite wrun2_app.
  destruct (wset2_iss ob_cur iss a1 Hc Hcur eq_refl Hiss
              (ltac:(cbn; rewrite Hps; intros s [])) (ltac:(cbn; rewrite Hpr; intros r []))) as (ps' & pr' & Riss & Hps' & Hpr').
  rewrite Riss. rewrite wrun2_app. cbn [wrun2]. rewrite wset2_commit. cbn [wrun2]. rewrite (wset2_trywait _ par) by (cbn; exact Hm). cbn [wrun2].
  cbn [x1 wq wps wpr wt waw waf wv xm xu a1].
  set (q2 := wq (x1 a) ++ [mk_wgmma_group ps' pr']).
  set (a2 := mk_wa2 (mk_wa q2 [] [] [] (waw (x1 a)) (waf (x1 a)) (wv (x1 a))) (MIdle (negb par) true) (xu a)).
  assert (Hr2 : forall r, In r (wregs (x1 a2)) -> In r AR).
  { intros r Hr. unfold wregs in Hr. cbn in Hr. apply in_concat in Hr as (l & Hl & Hr).
    apply in_map_iff in Hl as (gr & <- & Hgr). unfold q2 in Hgr. apply in_app_or in Hgr as [Hgr|[<-|[]]].
    - exact (proj2 (Hq gr Hgr) r Hr).
    - exact (Hpr' r Hr). }
  rewrite wrun2_app. destruct (wset2_rd rd a2 (negb par) Hrd eq_refl Hr2) as (t3 & u3 & Rrd). rewrite Rrd.
  rewrite wrun2_app. cbn [wrun2]. rewrite wset2_fen. cbn [wrun2]. rewrite wset2_wait. cbn [wrun2]. rewrite wset2_bar.
  cbn [wrun2 wset x1 wq wps wpr wt waw waf wv xm xu a2]. unfold q2.
  rewrite skipn_snoc_1 by exact Lqq.
  set (v3 := match wv (x1 a) with Some (g0, _, _) => Some (g0, true, false) | None => None end).
  set (a3 := mk_wa2 (mk_wa [mk_wgmma_group ps' pr'] [] [] t3 (waw (x1 a)) (waw (x1 a)) v3) (MIdle (negb par) true) false).
  assert (Hr3 : forall r, In r (wregs (x1 a3)) -> In r AR).
  { intros r Hr. unfold wregs in Hr. cbn in Hr. rewrite app_nil_r in Hr. exact (Hpr' r Hr). }
  rewrite wrun2_app. destruct (wset2_scx tpre a3 Htp Hr3) as (t4 & Rtp). rewrite Rtp.
  rewrite wrun2_app. rewrite (wset2_tma_iss _ (negb par) true) by reflexivity. cbn [x1].
  set (a4 := mk_wa2 (wset (x1 a3) t4) (MLoad (negb par) 2) false).
  assert (Hfree : forall s, In s ob_nxt -> ~ In s (wgq_a (x1 a4))).
  { intros s Hs Hin. unfold wgq_a in Hin. cbn in Hin. rewrite !app_nil_r in Hin.
    exact (Hd s (Hps' s Hin) Hs). }
  rewrite wrun2_app. destruct (wset2_st ob_nxt st a4 Hn Hfree Lw Hst Hr3) as (w5 & f5 & t5 & Rst & Lw5 & Lf5 & Hw5 & Hin5).
  rewrite Rst.
  cbn [wrun2]. rewrite wset2_fen. cbn [wrun2]. rewrite wset2_bar. cbn [wrun2].
  eexists. split; [reflexivity|].
  unfold h2inv. cbn [x1 wq wps wpr wt waw waf wv xm xu a4 a3].
  refine (conj (le_n 1) (conj _ (conj eq_refl (conj eq_refl (conj Lw5 (conj Lw5 (conj _ (conj eq_refl (conj eq_refl _))))))))).
  - intros gr [<-|[]]. split; [exact Hps'|exact Hpr'].
  - intros s Hs. pose proof (Hin5 s (Hinc s Hs)). split; assumption.
  - destruct Hv as [Ev|(g' & Ev & Lg)]; unfold v3; rewrite Ev; [left; reflexivity|right; exists g'; split; [reflexivity|exact Lg]].
Qed.

Lemma chunk_run : forall g c a, wtma_chunk_ok c -> h2inv g true ob0 ob1 a ->
  exists a', wrun2' a (wtma_chunk_acts c) = Some a' /\ h2inv g true ob0 ob1 a'.
Proof.
  intros g c a (Hi0 & Hr0 & Htp0 & (Hs0 & _ & Hinc0) & Hi1 & Hr1 & Htp1 & (Hs1 & _ & Hinc1)) Ha.
  unfold wtma_chunk_acts.
  match goal with |- exists a', wrun2' a ?L = Some a' /\ _ =>
    replace L with
      (([ActWgmmaFence 0] ++ wtc_h0_iss c ++ [ActWgmmaCommit 0; ActMbarTryWait 0 0 true false] ++
        wtc_h0_rd c ++ [wfen; ActWgmmaWait 0 1; wbar] ++ wtc_h0_tpre c ++ tma_iss_acts ++
        wtc_h0_st c ++ [wfen; wbar]) ++
       ([ActWgmmaFence 0] ++ wtc_h1_iss c ++ [ActWgmmaCommit 0; ActMbarTryWait 0 0 false false] ++
        wtc_h1_rd c ++ [wfen; ActWgmmaWait 0 1; wbar] ++ wtc_h1_tpre c ++ tma_iss_acts ++
        wtc_h1_st c ++ [wfen; wbar])) by (rewrite <- !app_assoc; reflexivity)
  end.
  rewrite wrun2_app.
  destruct (half_step_run g true ob0 ob1 _ _ _ _ a Hob0 Hob1 Hdisj Hi0 Hr0 Htp0 Hs0 Hinc0 Ha) as (a1 & R1 & H1).
  rewrite R1.
  assert (Hdisj' : forall s, In s ob1 -> ~ In s ob0) by (intros s H1s H0s; exact (Hdisj s H0s H1s)).
  exact (half_step_run g false ob1 ob0 _ _ _ _ a1 Hob1 Hob0 Hdisj' Hi1 Hr1 Htp1 Hs1 Hinc1 H1).
Qed.

Lemma chunks_run : forall g cs a, Forall wtma_chunk_ok cs -> h2inv g true ob0 ob1 a ->
  exists a', wrun2' a (concat (map wtma_chunk_acts cs)) = Some a' /\ h2inv g true ob0 ob1 a'.
Proof.
  intros g. induction cs as [|c cs IH]; intros a Hcs Ha; [exists a; split; [reflexivity|exact Ha]|].
  inversion Hcs as [|? ? Hc Hcs']; subst. cbn [map concat]. rewrite wrun2_app.
  destruct (chunk_run g c a Hc Ha) as (a1 & R1 & H1). rewrite R1. exact (IH a1 Hcs' H1).
Qed.

Lemma wtma_tile_run : forall t g a, wtma_tile_ok t -> t2inv g a ->
  exists a', wrun2' a (wtma_tile_acts t g) = Some a' /\ t2inv (S g) a'.
Proof.
  intros t g a (Hpre & Hrd0 & Htp1 & (Hst0 & _ & Hinc0) & Hcs & Hli0 & Hlr0 & (Hls0 & _ & Hinc1) & Hli1 & Hepi)
    (Hq & Hps & Hpr & Lw & Lf & [rd0 Hm] & Hu & Hv).
  unfold wtma_tile_acts.
  assert (Hwr0 : wregs (x1 a) = []) by (unfold wregs; rewrite Hq, Hpr; reflexivity).
  rewrite wrun2_app. destruct (wset2_sc0 _ a Hpre Hwr0) as (t1 & Rpre). rewrite Rpre.
  rewrite wrun2_app. rewrite (wset2_tma_iss _ false rd0) by (cbn; assumption).
  rewrite wrun2_app. cbn [wrun2]. rewrite wset2_bar. cbn [wrun2].
  rewrite (wset2_trywait _ false) by reflexivity. cbn [wrun2 wset negb x1 wq wps wpr wt waw waf wv xm xu]. rewrite Hq, Hps, Hpr.
  set (v1 := match wv (x1 a) with Some (g0, _, _) => Some (g0, true, false) | None => None end).
  set (a1 := mk_wa2 (mk_wa [] [] [] t1 (waw (x1 a)) (waf (x1 a)) v1) (MIdle true true) false).
  rewrite wrun2_app. destruct (wset2_rd _ a1 true Hrd0 eq_refl (ltac:(unfold wregs; cbn; intros r []))) as (t2 & u2 & Rrd0).
  rewrite Rrd0. rewrite wrun2_app. cbn [wrun2]. rewrite wset2_fen. cbn [wrun2]. rewrite wset2_bar.
  cbn [wrun2 wset x1 wq wps wpr wt waw waf wv xm xu a1].
  set (v2 := match v1 with Some (g0, _, _) => Some (g0, true, false) | None => None end).
  set (a2 := mk_wa2 (mk_wa [] [] [] t2 (waw (x1 a)) (waw (x1 a)) v2) (MIdle true true) false).
  rewrite wrun2_app. destruct (wset2_scx _ a2 Htp1 (ltac:(unfold wregs; cbn; intros r []))) as (t3 & Rtp1). rewrite Rtp1.
  rewrite wrun2_app. rewrite (wset2_tma_iss _ true true) by reflexivity. cbn [x1].
  set (a3 := mk_wa2 (wset (x1 a2) t3) (MLoad true 2) false).
  rewrite wrun2_app. destruct (wset2_st ob0 _ a3 Hob0 (ltac:(unfold wgq_a; cbn; intros s _ [])) Lw Hst0
              (ltac:(unfold wregs; cbn; intros r []))) as (w4 & f4 & t4 & Rst0 & Lw4 & Lf4 & Hw4 & Hin4).
  rewrite Rst0. rewrite wrun2_app. cbn [wrun2]. rewrite wset2_fen. cbn [wrun2]. rewrite wset2_bar.
  cbn [wrun2 wset x1 wq wps wpr wt waw waf wv xm xu a3 a2].
  set (v4 := match v2 with Some (g0, _, _) => Some (g0, true, false) | None => None end).
  set (a4 := mk_wa2 (mk_wa [] [] [] t4 w4 w4 v4) (MLoad true 2) false).
  assert (Ha4 : h2inv g true ob0 ob1 a4).
  { unfold h2inv. cbn [x1 wq wps wpr wt waw waf wv xm xu a4].
    refine (conj (le_0_n 1) (conj (fun _ (H : False) => match H with end) (conj eq_refl (conj eq_refl (conj Lw4 (conj Lw4 (conj _ (conj eq_refl (conj eq_refl _))))))))).
    - intros s Hs. pose proof (Hin4 s (Hinc0 s Hs)). split; assumption.
    - destruct Hv as [Ev|(g' & Ev & Lg)]; unfold v4, v2, v1; rewrite Ev; [left; reflexivity|right; exists g'; split; [reflexivity|exact Lg]]. }
  rewrite wrun2_app. destruct (chunks_run g (wtt_chunks t) a4 Hcs Ha4) as (a5 & Rcs & H5). rewrite Rcs.
  destruct H5 as (Lqq5 & Hq5 & Hps5 & Hpr5 & Lw5 & Lf5 & Hcur5 & Hm5 & Hu5 & Hv5).
  rewrite wrun2_app, wrun2_one, wset2_wgfence; cbv iota.
  set (a5' := mk_wa2 (mk_wa (wq (x1 a5)) (wps (x1 a5)) (wpr (x1 a5)) [] (waw (x1 a5)) (waf (x1 a5)) (wv (x1 a5))) (xm a5) (xu a5)).
  rewrite wrun2_app. destruct (wset2_iss ob0 _ a5' Hob0 Hcur5 eq_refl Hli0
              (ltac:(cbn; rewrite Hps5; intros s [])) (ltac:(cbn; rewrite Hpr5; intros r []))) as (ps6 & pr6 & Rli0 & Hps6 & Hpr6).
  rewrite Rli0. rewrite wrun2_app. cbn [wrun2]. rewrite wset2_commit. cbn [wrun2]. rewrite (wset2_trywait _ true) by (cbn; exact Hm5). cbn [wrun2].
  cbn [negb x1 wq wps wpr wt waw waf wv xm xu a5'].
  set (q6 := wq (x1 a5) ++ [mk_wgmma_group ps6 pr6]).
  set (a6 := mk_wa2 (mk_wa q6 [] [] [] (waw (x1 a5)) (waf (x1 a5)) (wv (x1 a5))) (MIdle false true) (xu a5)).
  assert (Hr6 : forall r, In r (wregs (x1 a6)) -> In r AR).
  { intros r Hr. unfold wregs in Hr. cbn in Hr. apply in_concat in Hr as (l & Hl & Hr).
    apply in_map_iff in Hl as (gr & <- & Hgr). unfold q6 in Hgr. apply in_app_or in Hgr as [Hgr|[<-|[]]].
    - exact (proj2 (Hq5 gr Hgr) r Hr).
    - exact (Hpr6 r Hr). }
  rewrite wrun2_app. destruct (wset2_rd _ a6 false Hlr0 eq_refl Hr6) as (t7 & u7 & Rlr0). rewrite Rlr0.
  rewrite wrun2_app. cbn [wrun2]. rewrite wset2_fen. cbn [wrun2]. rewrite wset2_wait. cbn [wrun2]. rewrite wset2_bar.
  cbn [wrun2 wset x1 wq wps wpr wt waw waf wv xm xu a6]. unfold q6. rewrite skipn_snoc_1 by exact Lqq5.
  set (v7 := match wv (x1 a5) with Some (g0, _, _) => Some (g0, true, false) | None => None end).
  set (a7 := mk_wa2 (mk_wa [mk_wgmma_group ps6 pr6] [] [] t7 (waw (x1 a5)) (waw (x1 a5)) v7) (MIdle false true) false).
  assert (Hfree7 : forall s, In s ob1 -> ~ In s (wgq_a (x1 a7))).
  { intros s Hs Hin. unfold wgq_a in Hin. cbn in Hin. rewrite !app_nil_r in Hin. exact (Hdisj s (Hps6 s Hin) Hs). }
  assert (Hr7 : forall r, In r (wregs (x1 a7)) -> In r AR).
  { intros r Hr. unfold wregs in Hr. cbn in Hr. rewrite app_nil_r in Hr. exact (Hpr6 r Hr). }
  rewrite wrun2_app. destruct (wset2_st ob1 _ a7 Hob1 Hfree7 Lw5 Hls0 Hr7) as (w8 & f8 & t8 & Rls0 & Lw8 & Lf8 & Hw8 & Hin8).
  rewrite Rls0. rewrite wrun2_app. cbn [wrun2]. rewrite wset2_fen. cbn [wrun2]. rewrite wset2_bar.
  cbn [wrun2 x1 wq wps wpr wt waw waf wv xm xu a7].
  set (v8 := match v7 with Some (g0, _, _) => Some (g0, true, false) | None => None end).
  rewrite wrun2_app, wrun2_one, wset2_wgfence; cbv iota. cbn [x1 wq wps wpr wt waw waf wv xm xu].
  set (a8' := mk_wa2 (mk_wa [mk_wgmma_group ps6 pr6] [] [] [] w8 w8 v8) (MIdle false true) false).
  rewrite wrun2_app. destruct (wset2_iss ob1 _ a8' Hob1 (fun s Hs => conj (Hin8 s (Hinc1 s Hs)) (Hin8 s (Hinc1 s Hs))) eq_refl Hli1
              (ltac:(cbn; intros s [])) (ltac:(cbn; intros r []))) as (ps9 & pr9 & Rli1 & Hps9 & Hpr9).
  rewrite Rli1. rewrite wrun2_app, wrun2_one, wset2_commit; cbv iota.
  change [ActWgmmaWait 0 0; ActVoteStore 0 vs 4 g false; wbar; ActVoteRead 0 vs 4 g]
    with ([ActWgmmaWait 0 0] ++ [ActVoteStore 0 vs 4 g false; wbar; ActVoteRead 0 vs 4 g]).
  rewrite !wrun2_app, wrun2_one, wset2_wait; cbv iota.
  cbn [x1 wq wps wpr wt waw waf wv xm xu a8']. rewrite Nat.sub_0_r, skipn_all.
  assert (Hv8 : v8 = None \/ exists g', v8 = Some (g', true, false) /\ g' < g).
  { destruct Hv5 as [Ev|(g' & Ev & Lg)]; unfold v8, v7; rewrite Ev; [left; reflexivity|right; exists g'; split; [reflexivity|exact Lg]]. }
  assert (Hv_step : forall v, v = None \/ (exists g', v = Some (g', true, false) /\ g' < g) ->
    wrun2' (mk_wa2 (mk_wa [] [] [] [] w8 w8 v) (MIdle false true) false)
           [ActVoteStore 0 vs 4 g false; wbar; ActVoteRead 0 vs 4 g] =
    Some (mk_wa2 (mk_wa [] [] [] [] w8 w8 (Some (g, true, true))) (MIdle false true) false)).
  { intros v [->|(g' & -> & Lg)]; cbn [wrun2 wstep2 wstep lift2 x1 wq wps wpr wt waw waf wv xm xu];
      repeat (rewrite ?Nat.eqb_refl, ?wset2_bar; try rewrite (proj2 (Nat.ltb_lt _ _) Lg);
              cbn [andb negb lift2 x1 wq wps wpr wt waw waf wv xm xu]); reflexivity. }
  rewrite (Hv_step v8 Hv8).
  rewrite wrun2_app. set (a10 := mk_wa2 (mk_wa [] [] [] [] w8 w8 (Some (g, true, true))) (MIdle false true) false).
  destruct (wset2_sc0 _ a10 Hepi eq_refl) as (t11 & Repi); rewrite Repi.
  rewrite wrun2_one, wset2_bar; eexists; split; [reflexivity|].
  unfold t2inv; cbn [wset x1 wq wps wpr wt waw waf wv xm xu a10].
  refine (conj eq_refl (conj eq_refl (conj eq_refl (conj Lw8 (conj Lw8 (conj (ex_intro _ true eq_refl) (conj eq_refl _))))))).
  right; exists g; split; [reflexivity|lia].
Qed.

Lemma wtma_tiles_run : forall ts g a, Forall wtma_tile_ok ts -> t2inv g a ->
  exists a', wrun2' a (concat (map (fun p => wtma_tile_acts (snd p) (fst p)) (combine (seq g (length ts)) ts))) = Some a' /\
    t2inv (g + length ts) a'.
Proof.
  induction ts as [|t ts IH]; intros g a Hts Ha.
  - exists a. rewrite Nat.add_0_r. split; [reflexivity|exact Ha].
  - inversion Hts as [|? ? Ht Hts']; subst. cbn [length seq combine map concat fst snd]. rewrite wrun2_app.
    destruct (wtma_tile_run t g a Ht Ha) as (a1 & R1 & H1). rewrite R1.
    destruct (IH (S g) a1 Hts' H1) as (a2 & R2 & H2). exists a2. split; [exact R2|].
    replace (g + S (length ts)) with (S g + length ts) by lia. exact H2.
Qed.

Theorem wtma_prog_bridge_safe : forall pre ts, forallb is_sc0 pre = true -> Forall wtma_tile_ok ts ->
  bridge_safe (wst0 n) (solo (wtma_prog pre ts)).
Proof.
  intros pre ts Hpre Hts. apply (wrun2_bridge_safe n vs sa sb Hvs Hsa Hsb Hsav Hsbv Hsab).
  unfold wtma_prog. rewrite wrun2_app.
  destruct (wset2_sc0 pre wa2_0' Hpre eq_refl) as (t1 & R1). rewrite R1.
  rewrite wrun2_app. unfold wbar. cbn [wrun2 wstep2 wstep lift2 wset x1 xm xu wa2_0 wa0 wq wps wpr wt waw waf wv Nat.eqb andb].
  set (a1 := mk_wa2 (mk_wa [] [] [] t1 (repeat false n) (repeat false n) None) (MIdle false false) false).
  assert (Ha1 : t2inv 0 a1).
  { unfold t2inv. cbn [x1 wq wps wpr wt waw waf wv xm xu a1]. rewrite !repeat_length.
    repeat split; eauto. }
  destruct (wtma_tiles_run ts 0 a1 Hts Ha1) as (a2 & R2 & _). rewrite R2. discriminate.
Qed.

(** *** Thread-settledness ([thread_settled]) *)
Lemma qv_sat_tma_iss_st : forall ob st,
  (forall s, In s ob -> s < n /\ s <> vs /\ stg sa sb s = false) ->
  forallb (st_okb ob) st = true -> NoDup (written st) ->
  runs_to (sat vs) (sat vs) (tma_iss_acts ++ st ++ [wfen; wbar]).
Proof.
  intros ob st Hob Hst Hnd t ((A & B & C & D & E & F & G & I0) & Q).
  destruct t as [w rd mb f fm ar ae l cp wg bk]. cbn in A, B, C, D, E, F, G, I0. subst.
  assert (Htma : settle_run (mk_thread_sync [] [] [] false false [] [] false cp wg bk) tma_iss_acts =
                 Some (mk_thread_sync [] [] [] false false [] [0] false cp wg bk)) by reflexivity.
  rewrite settle_run_app, Htma, settle_run_app.
  assert (Hel : forall x, In x st -> is_sc0 x = true \/ exists s, x = ActGenericWrite 0 s).
  { intros x Hx. pose proof (proj1 (forallb_forall _ _) Hst x Hx) as E'. unfold st_okb in E'.
    apply orb_true_iff in E' as [E'|E']; [left; exact (scx_sc0 AR x E')|].
    destruct x; try discriminate. destruct r; [|discriminate]. right. exists s. reflexivity. }
  destruct (wwrites_settle st (mk_thread_sync [] [] [] false false [] [0] false cp wg bk) Hnd Hel eq_refl
              (fun s _ H => H) (fun s _ H => H)) as (t1 & R1 & W1).
  rewrite R1. destruct t1 as [w1 rd1 mb1 f1 fm1 ar1 ae1 l1 cp1 wg1 bk1]. cbn [ts_wg] in W1. subst wg1.
  cbn [settle_run settle_step]. eexists. split; [reflexivity|]. split; [repeat split|exact Q].
Qed.

Lemma qv_sat_rd_bar : forall rd, forallb rd_okb rd = true ->
  forall k, runs_to (sat vs) (sat vs) (rd ++ [wfen; ActWgmmaWait 0 k; wbar]).
Proof.
  intros rd Hrd k t Ht. rewrite !settle_run_app.
  assert (Hrd_run : forall l t0, forallb rd_okb l = true -> ts_w t0 = [] -> ts_l t0 = false ->
            exists t1, settle_run t0 l = Some t1 /\ ts_wg t1 = ts_wg t0).
  { induction l as [|x l IH]; intros t0 Hl Hw0 Hl0; [exists t0; split; reflexivity|].
    cbn [forallb] in Hl. apply andb_prop in Hl as [Hx Hl]. unfold rd_okb in Hx.
    apply orb_true_iff in Hx as [Hx|Hx].
    - cbn [settle_run]. rewrite (sc0_settle t0 x (scx_sc0 AR x Hx)). exact (IH t0 Hl Hw0 Hl0).
    - destruct x; try discriminate. destruct r; try discriminate.
      destruct t0 as [w0 rd0 mb0 f0 fm0 ar0 ae0 l0 cp0 wg0 bk0]. cbn in Hw0, Hl0. subst.
      cbn [settle_run settle_step no_slot_of].
      destruct (IH (mk_thread_sync [] (s :: rd0) mb0 f0 fm0 ar0 ae0 false cp0 wg0 bk0) Hl eq_refl eq_refl) as (t1 & R1 & W1).
      exists t1. split; [exact R1|exact W1]. }
  destruct Ht as ((A & B & C & D & E & F & G & I0) & Q).
  destruct (Hrd_run rd t Hrd A I0) as (t1 & R1 & W1). rewrite R1.
  destruct t1 as [w1 rd1 mb1 f1 fm1 ar1 ae1 l1 cp1 [q1 p1] bk1]. cbn [ts_wg] in W1.
  cbn [settle_run settle_step]. eexists. split; [reflexivity|]. split; [repeat split|].
  intros s Hs. apply Q. rewrite <- W1. cbn in Hs |- *.
  destruct Hs as [Hs|Hs]; [left; exact (concat_skipn_in _ _ _ Hs)|right; exact Hs].
Qed.

Lemma qv_sat_rd_fen_bar : forall rd, forallb rd_okb rd = true ->
  runs_to (sat vs) (sat vs) (rd ++ [wfen; wbar]).
Proof.
  intros rd Hrd t Ht. rewrite !settle_run_app.
  assert (Hrd_run : forall l t0, forallb rd_okb l = true -> ts_w t0 = [] -> ts_l t0 = false ->
            exists t1, settle_run t0 l = Some t1 /\ ts_wg t1 = ts_wg t0).
  { induction l as [|x l IH]; intros t0 Hl Hw0 Hl0; [exists t0; split; reflexivity|].
    cbn [forallb] in Hl. apply andb_prop in Hl as [Hx Hl]. unfold rd_okb in Hx.
    apply orb_true_iff in Hx as [Hx|Hx].
    - cbn [settle_run]. rewrite (sc0_settle t0 x (scx_sc0 AR x Hx)). exact (IH t0 Hl Hw0 Hl0).
    - destruct x; try discriminate. destruct r; try discriminate.
      destruct t0 as [w0 rd0 mb0 f0 fm0 ar0 ae0 l0 cp0 wg0 bk0]. cbn in Hw0, Hl0. subst.
      cbn [settle_run settle_step no_slot_of].
      destruct (IH (mk_thread_sync [] (s :: rd0) mb0 f0 fm0 ar0 ae0 false cp0 wg0 bk0) Hl eq_refl eq_refl) as (t1 & R1 & W1).
      exists t1. split; [exact R1|exact W1]. }
  destruct Ht as ((A & B & C & D & E & F & G & I0) & Q).
  destruct (Hrd_run rd t Hrd A I0) as (t1 & R1 & W1). rewrite R1.
  destruct t1 as [w1 rd1 mb1 f1 fm1 ar1 ae1 l1 cp1 wg1 bk1]. cbn [ts_wg] in W1. subst wg1.
  cbn [settle_run settle_step]. eexists. split; [reflexivity|]. split; [repeat split|exact Q].
Qed.

Lemma qv_sat_wiss : forall ob l, (forall s, In s ob -> s < n /\ s <> vs /\ stg sa sb s = false) ->
  forallb (wiss_okb ob) l = true -> runs_to (sat vs) (sat vs) l.
Proof.
  intros ob. induction l as [|x l IH]; intros Hob Hl t Ht; [exists t; split; [reflexivity|exact Ht]|].
  cbn [forallb] in Hl. apply andb_prop in Hl as [Hx Hl]. unfold wiss_okb in Hx.
  destruct x; try discriminate. destruct r; try discriminate.
  repeat rewrite andb_true_iff in Hx. destruct Hx as (((_ & _) & Hin) & _).
  destruct t as [w0 rd0 mb0 f0 fm0 ar0 ae0 l0 cp0 [q0 p0] bk0].
  destruct Ht as ((A & B & C & D & E & F & G & I0) & Q). cbn in A, B, C, D, E, F, G, I0. subst.
  cbn [settle_run settle_step]. rewrite no_slot_of_nil. cbn.
  apply (IH Hob Hl). split; [repeat split|].
  intros s Hs. cbn in Hs. destruct Hs as [Hs|Hs]; [exact (Q s (or_introl Hs))|].
  apply in_app_or in Hs as [Hs|Hs]; [|exact (Q s (or_intror Hs))].
  pose proof (proj1 (forallb_forall _ _) Hin s Hs) as E. apply nat_in_list_true_iff in E.
  exact (proj1 (proj2 (Hob s E))).
Qed.

Lemma qv_sat_trywait : forall b, runs_to (sat vs) (sat vs) [ActMbarTryWait 0 0 b false].
Proof.
  intros b t ((A & B & C & D & E & F & G & I0) & Q).
  destruct t as [w rd mb f fm ar ae l cp wg bk]. cbn in *. subst.
  eexists. split; [reflexivity|]. split; [repeat split|exact Q].
Qed.

Lemma qv_sat_st_bar : forall ob st,
  (forall s, In s ob -> s < n /\ s <> vs /\ stg sa sb s = false) ->
  forallb (st_okb ob) st = true -> NoDup (written st) ->
  runs_to (sat vs) (sat vs) (st ++ [wfen; wbar]).
Proof.
  intros ob st Hob Hst Hnd t ((A & B & C & D & E & F & G & I0) & Q).
  rewrite settle_run_app.
  assert (Hel : forall x, In x st -> is_sc0 x = true \/ exists s, x = ActGenericWrite 0 s).
  { intros x Hx. pose proof (proj1 (forallb_forall _ _) Hst x Hx) as E'. unfold st_okb in E'.
    apply orb_true_iff in E' as [E'|E']; [left; exact (scx_sc0 AR x E')|].
    destruct x; try discriminate. destruct r; [|discriminate]. right. exists s. reflexivity. }
  destruct (wwrites_settle st t Hnd Hel I0 (ltac:(rewrite B; intros s _ [])) (ltac:(rewrite A; intros s _ [])))
    as (t1 & R1 & W1).
  rewrite R1. destruct t1 as [w1 rd1 mb1 f1 fm1 ar1 ae1 l1 cp1 wg1 bk1]. cbn [ts_wg] in W1. subst wg1.
  cbn [settle_run settle_step]. eexists. split; [reflexivity|]. split; [repeat split|exact Q].
Qed.

Lemma half_step_settle : forall par ob_cur ob_nxt iss rd tpre st,
  (forall s, In s ob_cur -> s < n /\ s <> vs /\ stg sa sb s = false) ->
  (forall s, In s ob_nxt -> s < n /\ s <> vs /\ stg sa sb s = false) ->
  forallb (wiss_okb ob_cur) iss = true ->
  forallb rd_okb rd = true ->
  forallb (is_scx AR) tpre = true ->
  forallb (st_okb ob_nxt) st = true -> NoDup (written st) ->
  runs_to (sat vs) (sat vs)
    ([ActWgmmaFence 0] ++ iss ++ [ActWgmmaCommit 0; ActMbarTryWait 0 0 par false] ++
     rd ++ [wfen; ActWgmmaWait 0 1; wbar] ++ tpre ++ tma_iss_acts ++ st ++ [wfen; wbar]).
Proof.
  intros par ob_cur ob_nxt iss rd tpre st Hc Hn Hiss Hrd Htp Hst Hnd.
  apply (runs_to_app _ (sat vs)); [intros t Ht; destruct t; eexists; split; [reflexivity|exact Ht]|].
  apply (runs_to_app _ (sat vs)); [exact (qv_sat_wiss ob_cur iss Hc Hiss)|].
  apply (runs_to_app _ (sat vs) _ [ActWgmmaCommit 0; ActMbarTryWait 0 0 par false]).
  { change [ActWgmmaCommit 0; ActMbarTryWait 0 0 par false] with ([ActWgmmaCommit 0] ++ [ActMbarTryWait 0 0 par false]).
    exact (runs_to_app _ (sat vs) _ _ _ (commit_settle vs) (qv_sat_trywait par)). }
  match goal with |- runs_to _ _ ?L =>
    replace L with ((rd ++ [wfen; ActWgmmaWait 0 1; wbar]) ++ tpre ++ (tma_iss_acts ++ st ++ [wfen; wbar]))
      by (rewrite <- !app_assoc; reflexivity)
  end.
  apply (runs_to_app _ (sat vs)); [exact (qv_sat_rd_bar rd Hrd 1)|].
  apply (runs_to_app _ (sat vs)); [exact (sc0s_settle tpre (sat vs) (scxs_sc0s AR tpre Htp))|].
  exact (qv_sat_tma_iss_st ob_nxt st Hn Hst Hnd).
Qed.

Lemma wtma_tile_settle : forall t g, wtma_tile_ok t -> runs_to (sat vs) (sat vs) (wtma_tile_acts t g).
Proof.
  intros t g (Hpre & Hrd0 & Htp1 & (Hst0 & Hnd0' & _) & Hcs & Hli0 & Hlr0 & (Hls0 & Hnd1' & _) & Hli1 & Hepi).
  unfold wtma_tile_acts.
  match goal with |- runs_to _ _ ?L =>
    replace L with
      (wtt_pre t ++ (tma_iss_acts ++ [wbar]) ++ [ActMbarTryWait 0 0 false false] ++
       (wtt_rd0 t ++ [wfen; wbar]) ++ wtt_tpre1 t ++ (tma_iss_acts ++ wtt_st0 t ++ [wfen; wbar]) ++
       concat (map wtma_chunk_acts (wtt_chunks t)) ++
       [ActWgmmaFence 0] ++ wtt_lh0_iss t ++ [ActWgmmaCommit 0; ActMbarTryWait 0 0 true false] ++
       (wtt_lh0_rd t ++ [wfen; ActWgmmaWait 0 1; wbar]) ++ (wtt_lh0_st t ++ [wfen; wbar]) ++
       [ActWgmmaFence 0] ++ wtt_lh1_iss t ++ [ActWgmmaCommit 0] ++
       ([ActWgmmaWait 0 0; ActVoteStore 0 vs 4 g false; wbar; ActVoteRead 0 vs 4 g] ++ wtt_epi t ++ [wbar]))
      by (rewrite <- !app_assoc; reflexivity)
  end.
  apply (runs_to_app _ (sat vs)); [exact (sc0s_settle _ _ Hpre)|].
  apply (runs_to_app _ (sat vs)).
  { intros t0 ((A & B & C & D & E & F & G & I0) & Q). destruct t0; cbn in *; subst.
    eexists. split; [reflexivity|]. split; [repeat split|exact Q]. }
  apply (runs_to_app _ (sat vs)); [exact (qv_sat_trywait false)|].
  apply (runs_to_app _ (sat vs)); [exact (qv_sat_rd_fen_bar _ Hrd0)|].
  apply (runs_to_app _ (sat vs)); [exact (sc0s_settle _ _ (scxs_sc0s AR _ Htp1))|].
  apply (runs_to_app _ (sat vs)); [exact (qv_sat_tma_iss_st ob0 _ Hob0 Hst0 Hnd0')|].
  apply (runs_to_app _ (sat vs)).
  { induction Hcs as [|c cs Hc _ IH]; [intros t0 Ht0; exists t0; split; [reflexivity|exact Ht0]|].
    cbn [map concat]. apply (runs_to_app _ (sat vs)); [|exact IH].
    destruct Hc as (Hi0 & Hr0 & Htp0 & (Hs0 & Hn0 & _) & Hi1 & Hr1 & Htp1' & (Hs1 & Hn1 & _)).
    unfold wtma_chunk_acts.
    match goal with |- runs_to _ _ ?L =>
      replace L with
        (([ActWgmmaFence 0] ++ wtc_h0_iss c ++ [ActWgmmaCommit 0; ActMbarTryWait 0 0 true false] ++
          wtc_h0_rd c ++ [wfen; ActWgmmaWait 0 1; wbar] ++ wtc_h0_tpre c ++ tma_iss_acts ++
          wtc_h0_st c ++ [wfen; wbar]) ++
         ([ActWgmmaFence 0] ++ wtc_h1_iss c ++ [ActWgmmaCommit 0; ActMbarTryWait 0 0 false false] ++
          wtc_h1_rd c ++ [wfen; ActWgmmaWait 0 1; wbar] ++ wtc_h1_tpre c ++ tma_iss_acts ++
          wtc_h1_st c ++ [wfen; wbar])) by (rewrite <- !app_assoc; reflexivity)
    end.
    apply (runs_to_app _ (sat vs));
      [exact (half_step_settle true ob0 ob1 _ _ _ _ Hob0 Hob1 Hi0 Hr0 Htp0 Hs0 Hn0)
      |exact (half_step_settle false ob1 ob0 _ _ _ _ Hob1 Hob0 Hi1 Hr1 Htp1' Hs1 Hn1)]. }
  apply (runs_to_app _ (sat vs)); [intros t0 Ht0; destruct t0; eexists; split; [reflexivity|exact Ht0]|].
  apply (runs_to_app _ (sat vs)); [exact (qv_sat_wiss ob0 _ Hob0 Hli0)|].
  apply (runs_to_app _ (sat vs)).
  { change [ActWgmmaCommit 0; ActMbarTryWait 0 0 true false] with ([ActWgmmaCommit 0] ++ [ActMbarTryWait 0 0 true false]).
    exact (runs_to_app _ (sat vs) _ _ _ (commit_settle vs) (qv_sat_trywait true)). }
  apply (runs_to_app _ (sat vs)); [exact (qv_sat_rd_bar _ Hlr0 1)|].
  apply (runs_to_app _ (sat vs)); [exact (qv_sat_st_bar ob1 _ Hob1 Hls0 Hnd1')|].
  apply (runs_to_app _ (sat vs)); [intros t0 Ht0; destruct t0; eexists; split; [reflexivity|exact Ht0]|].
  apply (runs_to_app _ (sat vs)); [exact (qv_sat_wiss ob1 _ Hob1 Hli1)|].
  apply (runs_to_app _ (sat vs)); [exact (commit_settle vs)|].
  (* fin + final wbar *)
  intros t0 ((A & B & C & D & E & F & G & I0) & Q).
  destruct t0 as [w0 rd0 mb0 f0 fm0 ar0 ae0 l0 cp0 [q0 p0] bk0]. cbn in A, B, C, D, E, F, G, I0. subst.
  assert (Hr : existsb (Nat.eqb vs) (concat (firstn (length q0 - 0) q0) ++ []) = false).
  { destruct (existsb (Nat.eqb vs) (concat (firstn (length q0 - 0) q0) ++ [])) eqn:E0; [|reflexivity]. exfalso.
    change (nat_in_list vs (concat (firstn (length q0 - 0) q0) ++ []) = true) in E0.
    apply nat_in_list_true_iff in E0. rewrite app_nil_r in E0.
    exact (Q vs (or_introl (concat_firstn_in _ _ _ E0)) eq_refl). }
  rewrite settle_run_app. cbn [settle_run settle_step]. unfold no_slot_of, nat_in_list, gq_retired, gq_wait. cbn [fst snd forallb andb negb]. rewrite Hr. cbn.
  rewrite settle_run_app.
  set (t1 := mk_thread_sync [] [vs] [] false false [] [] false cp0 (skipn (length q0 - 0) q0, p0) bk0).
  destruct (sc0s_settle (wtt_epi t) (fun t' => t' = t1) Hepi t1 eq_refl) as (t2 & R2 & ->).
  rewrite R2. cbn [settle_run settle_step]. eexists. split; [reflexivity|]. split; [repeat split|].
  intros s Hs. apply Q. cbn in Hs |- *.
  destruct Hs as [Hs|Hs]; [left; exact (concat_skipn_in _ _ _ Hs)|right; exact Hs].
Qed.

Theorem wtma_prog_settled : forall pre ts, forallb is_sc0 pre = true -> Forall wtma_tile_ok ts ->
  thread_settled (wtma_prog pre ts).
Proof.
  intros pre ts Hpre Hts. unfold thread_settled.
  assert (Hrun : runs_to (sat vs) (sat vs) (wtma_prog pre ts)).
  { unfold wtma_prog.
    apply (runs_to_app _ (sat vs)); [exact (sc0s_settle pre (sat vs) Hpre)|].
    apply (runs_to_app _ (sat vs)).
    { intros t0 ((A & B & C & D & E & F & G & I0) & Q). destruct t0; cbn in *; subst.
      eexists. split; [reflexivity|]. split; [repeat split|exact Q]. }
    generalize 0 as g. induction Hts as [|t ts Ht _ IH]; intros g.
    - intros t0 Ht0; exists t0; split; [reflexivity|exact Ht0].
    - cbn [length seq combine map concat fst snd].
      exact (runs_to_app _ (sat vs) _ _ _ (wtma_tile_settle t g Ht) (IH (S g))). }
  destruct (Hrun thread_sync0 (sat0 vs)) as (t' & E & _). rewrite E. discriminate.
Qed.

Theorem wtma_prog_one_role : forall pre ts, forallb is_sc0 pre = true -> Forall wtma_tile_ok ts ->
  bridge_safe (wst0 n) (solo (wtma_prog pre ts)) /\ thread_settled (wtma_prog pre ts).
Proof. intros pre ts Hp Hts. split; [exact (wtma_prog_bridge_safe pre ts Hp Hts)|exact (wtma_prog_settled pre ts Hp Hts)]. Qed.

End WgTmaProgram.

(** ** Part 2: Statement-level TMA kernel, decidable checks, and gate *)
Record wtmtile : Type := mk_wtmtile {
  wtmt_lead : string;
  wtmt_tx_ssa : string;
  wtmt_tx_bytes : nat;
  wtmt_tma_ptr : string;
  wtmt_tmb_ptr : string;
  wtmt_box_a : nat;
  wtmt_box_b : nat;
  wtmt_mph0 : string;
  wtmt_mph1 : string;
  wtmt_mticks : string;
  wtmt_pre : async_mlir_stmt;
  wtmt_iss0_ca : list string;
  wtmt_iss0_cb : list string;
  wtmt_rd0 : async_mlir_stmt;
  wtmt_tpre1 : async_mlir_stmt;
  wtmt_iss1_ca : list string;
  wtmt_iss1_cb : list string;
  wtmt_st0 : async_mlir_stmt;
  wtmt_civ : string;
  wtmt_cub : string;
  wtmt_cargs : list loop_arg;
  wtmt_h0_iss : async_mlir_stmt;
  wtmt_h0_rd : async_mlir_stmt;
  wtmt_h0_tpre : async_mlir_stmt;
  wtmt_h0_ca : list string;
  wtmt_h0_cb : list string;
  wtmt_h0_st : async_mlir_stmt;
  wtmt_h1_iss : async_mlir_stmt;
  wtmt_h1_rd : async_mlir_stmt;
  wtmt_h1_tpre : async_mlir_stmt;
  wtmt_h1_ca : list string;
  wtmt_h1_cb : list string;
  wtmt_h1_st : async_mlir_stmt;
  wtmt_lh0_iss : async_mlir_stmt;
  wtmt_lh0_rd : async_mlir_stmt;
  wtmt_lh0_st : async_mlir_stmt;
  wtmt_lh1_iss : async_mlir_stmt;
  wtmt_vname : string;
  wtmt_vpred : string;
  wtmt_vread : string;
  wtmt_epi : async_mlir_stmt
}.

Record wtmkernel : Type := mk_wtmkernel {
  wtm_init_pre : async_mlir_stmt;
  wtm_mbar_one : string;
  wtm_tiv : string;
  wtm_tlo : string;
  wtm_tup : string;
  wtm_tst : string;
  wtm_tile : wtmtile
}.

Section WtmStmt.
Variables sa sb vb : nat.

Definition s_mbar_init (lead one : string) : async_mlir_stmt :=
  AsyncSeq
    (AsyncRoleIf lead [0] true
       (AsyncSeq (AsyncNvvm (NvvmMbarInit (mk_mbar_ref 0) one 1))
                 (AsyncNvvm NvvmFenceMbarInit))
       None)
    sbar.

Definition s_tma_issue (t : wtmtile) (ca cb : list string) : async_mlir_stmt :=
  AsyncRoleIf (wtmt_lead t) [0] true
    (AsyncSeq (AsyncNvvm (NvvmMbarArriveExpectTx (mk_mbar_ref 0) (wtmt_tx_ssa t) (wtmt_tx_bytes t)))
      (AsyncSeq (AsyncNvvm (NvvmCpAsyncBulkTensorLoad (mk_smem_slot_ref sa 0) (wtmt_tma_ptr t) (mk_mbar_ref 0) ca None (wtmt_box_a t)))
                (AsyncNvvm (NvvmCpAsyncBulkTensorLoad (mk_smem_slot_ref sb 0) (wtmt_tmb_ptr t) (mk_mbar_ref 0) cb None (wtmt_box_b t)))))
    None.

Definition s_try_wait (t : wtmtile) (p : bool) : async_mlir_stmt :=
  AsyncNvvm (NvvmMbarTryWaitParityConst (mk_mbar_ref 0) (if p then wtmt_mph1 t else wtmt_mph0 t) (wtmt_mticks t) p).

Definition wtm_chunk_body (t : wtmtile) : async_mlir_stmt :=
  AsyncSeq
    (AsyncSeq s_wf (AsyncSeq (wtmt_h0_iss t) (AsyncSeq s_commit (AsyncSeq (s_try_wait t true)
      (AsyncSeq (wtmt_h0_rd t) (AsyncSeq s_fence (AsyncSeq (s_wait 1) (AsyncSeq sbar
        (AsyncSeq (wtmt_h0_tpre t) (AsyncSeq (s_tma_issue t (wtmt_h0_ca t) (wtmt_h0_cb t))
          (AsyncSeq (wtmt_h0_st t) (AsyncSeq s_fence sbar))))))))))))
    (AsyncSeq s_wf (AsyncSeq (wtmt_h1_iss t) (AsyncSeq s_commit (AsyncSeq (s_try_wait t false)
      (AsyncSeq (wtmt_h1_rd t) (AsyncSeq s_fence (AsyncSeq (s_wait 1) (AsyncSeq sbar
        (AsyncSeq (wtmt_h1_tpre t) (AsyncSeq (s_tma_issue t (wtmt_h1_ca t) (wtmt_h1_cb t))
          (AsyncSeq (wtmt_h1_st t) (AsyncSeq s_fence sbar)))))))))))).

Definition wtm_tile_body (t : wtmtile) : async_mlir_stmt :=
  AsyncSeq
    (AsyncSeq (wtmt_pre t) (AsyncSeq (s_tma_issue t (wtmt_iss0_ca t) (wtmt_iss0_cb t))
      (AsyncSeq sbar (AsyncSeq (s_try_wait t false)
        (AsyncSeq (wtmt_rd0 t) (AsyncSeq s_fence (AsyncSeq sbar
          (AsyncSeq (wtmt_tpre1 t) (AsyncSeq (s_tma_issue t (wtmt_iss1_ca t) (wtmt_iss1_cb t))
            (AsyncSeq (wtmt_st0 t) (AsyncSeq s_fence sbar)))))))))))
    (AsyncSeq
      (AsyncFor (wtmt_civ t) "%c0"%string (wtmt_cub t) "%c1"%string (wtmt_cargs t) (wtm_chunk_body t))
      (AsyncSeq
        (AsyncSeq s_wf (AsyncSeq (wtmt_lh0_iss t) (AsyncSeq s_commit (AsyncSeq (s_try_wait t true)
          (AsyncSeq (wtmt_lh0_rd t) (AsyncSeq s_fence (AsyncSeq (s_wait 1) (AsyncSeq sbar
            (AsyncSeq (wtmt_lh0_st t) (AsyncSeq s_fence sbar))))))))))
        (AsyncSeq
          (AsyncSeq s_wf (AsyncSeq (wtmt_lh1_iss t) s_commit))
          (AsyncSeq (s_wait 0) (AsyncSeq (AsyncNvvm (NvvmVoteStore (wtmt_vname t) (mk_smem_slot_ref vb 0) 4 (wtmt_vpred t)))
            (AsyncSeq sbar (AsyncSeq (AsyncNvvm (NvvmVoteRead (wtmt_vread t) [(mk_smem_slot_ref vb 0, 4)]))
              (AsyncSeq (wtmt_epi t) sbar)))))))).

Definition wtm_init_stmt (k : wtmkernel) : async_mlir_stmt :=
  AsyncSeq (wtm_init_pre k) (s_mbar_init (wtmt_lead (wtm_tile k)) (wtm_mbar_one k)).

(** Printed program (with actual tile lower bound [wtm_tlo] and step [wtm_tst]). *)
Definition wtm_print_prog (k : wtmkernel) : async_mlir_stmt :=
  AsyncSeq (wtm_init_stmt k)
    (AsyncFor (wtm_tiv k) (wtm_tlo k) (wtm_tup k) (wtm_tst k) [] (wtm_tile_body (wtm_tile k))).

(** Validator view (tile loop bounds [%c0] and [%c1], as [wk_prog] / [tl_prog]). *)
Definition wtm_prog (k : wtmkernel) : async_mlir_stmt :=
  AsyncSeq (wtm_init_stmt k)
    (AsyncFor (wtm_tiv k) "%c0"%string (wtm_tup k) "%c1"%string [] (wtm_tile_body (wtm_tile k))).
End WtmStmt.

(** ** Action list & decidable checks *)
Section WtmCheck.
Variable rs : ring_spec.
Variables ob0 ob1 : list nat.
Variables sa sb vb : nat.
Variable AR : list reg_id.

Notation base := (rs_slot_base rs).
Definition wtm_all_bufs : list nat := ob0 ++ ob1 ++ [sa; sb; vb].

Definition wtm_lay_okb : bool :=
  Nat.eqb (rs_mbar_depth rs) 1 && Nat.eqb (rs_tokens rs 0) 2 &&
  forallb (fun b => Nat.eqb (rs_slot_depth rs b) 1) wtm_all_bufs &&
  nodupb wtm_all_bufs &&
  nodupb (map base wtm_all_bufs).

Definition wtm_n : nat := S (list_max (map base wtm_all_bufs)).
Definition wtm_ob0 : list slot_id := map base ob0.
Definition wtm_ob1 : list slot_id := map base ob1.
Definition wtm_sa : slot_id := base sa.
Definition wtm_sb : slot_id := base sb.
Definition wtm_vs : slot_id := base vb.

Fixpoint wtm_iss_sb (ob : list nat) (s : async_mlir_stmt) : bool :=
  match s with
  | AsyncSeq x y => wtm_iss_sb ob x && wtm_iss_sb ob y
  | AsyncNvvm (NvvmWgmmaMmaAsync acc da db _ _ _ _ _ _) =>
      op_ref_okb ob 0 da && op_ref_okb ob 0 db && negb (Nat.eqb (ssr_buf da) (ssr_buf db)) &&
      nat_in_list (arr_reg_group acc) AR
  | _ => false
  end.

Fixpoint wtm_rd_sb (s : async_mlir_stmt) : bool :=
  match s with
  | AsyncSeq x y => wtm_rd_sb x && wtm_rd_sb y
  | AsyncNvvm (NvvmSmemLoadAt _ dst r _) =>
      Nat.eqb (ssr_stage r) 0 && (Nat.eqb (ssr_buf r) sa || Nat.eqb (ssr_buf r) sb) && no_ar AR [dst]
  | _ => scx_okb AR s
  end.

Definition wtm_st_okb (ob : list nat) (s : async_mlir_stmt) : bool := ref_okb' ob AR 0 s.

Definition wtmt_okb (t : wtmtile) : bool :=
  epi_okb (wtmt_pre t) && wtm_rd_sb (wtmt_rd0 t) && scx_okb AR (wtmt_tpre1 t) && wtm_st_okb ob0 (wtmt_st0 t) &&
  wtm_iss_sb ob0 (wtmt_h0_iss t) && wtm_rd_sb (wtmt_h0_rd t) && scx_okb AR (wtmt_h0_tpre t) && wtm_st_okb ob1 (wtmt_h0_st t) &&
  wtm_iss_sb ob1 (wtmt_h1_iss t) && wtm_rd_sb (wtmt_h1_rd t) && scx_okb AR (wtmt_h1_tpre t) && wtm_st_okb ob0 (wtmt_h1_st t) &&
  wtm_iss_sb ob0 (wtmt_lh0_iss t) && wtm_rd_sb (wtmt_lh0_rd t) && wtm_st_okb ob1 (wtmt_lh0_st t) &&
  wtm_iss_sb ob1 (wtmt_lh1_iss t) && epi_okb (wtmt_epi t).

Definition wtm_okb (k : wtmkernel) : bool :=
  wtm_lay_okb && sc_okb (wtm_init_pre k) && wtmt_okb (wtm_tile k).

Definition wtm_trace (bo : list nat -> bool) (tc : list nat -> nat) (k : wtmkernel) : list epoch_action :=
  stmt_trace T128 bo tc (wcfg rs) [0] false 0 [] (wtm_prog sa sb vb k).

(** ** Proof that [wtm_okb] gives [bridge_safe /\ thread_settled] *)
Section WtmSound.
Hypothesis Hlay : wtm_lay_okb = true.

Lemma wtm_lay_parts :
  rs_mbar_depth rs = 1 /\ rs_tokens rs 0 = 2 /\
  (forall b, In b wtm_all_bufs -> rs_slot_depth rs b = 1) /\
  NoDup wtm_all_bufs /\ NoDup (map base wtm_all_bufs).
Proof.
  unfold wtm_lay_okb in Hlay. repeat rewrite andb_true_iff in Hlay.
  destruct Hlay as ((((Hm & Ht) & Hd) & Hn1) & Hn2).
  refine (conj (proj1 (Nat.eqb_eq _ _) Hm) (conj (proj1 (Nat.eqb_eq _ _) Ht) (conj _ (conj (nodupb_NoDup' _ Hn1) (nodupb_NoDup' _ Hn2))))).
  intros b Hb. apply Nat.eqb_eq. exact (proj1 (forallb_forall _ _) Hd b Hb).
Qed.

Lemma wtm_base_inj : forall a b, In a wtm_all_bufs -> In b wtm_all_bufs -> base a = base b -> a = b.
Proof.
  intros a b Ha Hb E. destruct wtm_lay_parts as (_ & _ & _ & _ & Hnd).
  clear -Ha Hb E Hnd.
  induction wtm_all_bufs as [|x l IH]; [contradiction|].
  cbn in Hnd. inversion Hnd as [|? ? Hnx Hnd']; subst.
  destruct Ha as [<-|Ha]; destruct Hb as [<-|Hb]; try reflexivity.
  - exfalso. apply Hnx. rewrite E. apply in_map. exact Hb.
  - exfalso. apply Hnx. rewrite <- E. apply in_map. exact Ha.
  - exact (IH Ha Hb Hnd').
Qed.

Lemma wtm_slot_lt : forall b, In b wtm_all_bufs -> base b < wtm_n.
Proof.
  intros b Hb. unfold wtm_n.
  pose proof (in_list_max (base b) (map base wtm_all_bufs) (in_map base _ b Hb)). lia.
Qed.

Lemma wtm_in_all0 : forall b, In b ob0 -> In b wtm_all_bufs.
Proof. intros b Hb. unfold wtm_all_bufs. apply in_or_app. left. exact Hb. Qed.
Lemma wtm_in_all1 : forall b, In b ob1 -> In b wtm_all_bufs.
Proof. intros b Hb. unfold wtm_all_bufs. apply in_or_app. right. apply in_or_app. left. exact Hb. Qed.
Lemma wtm_in_sa : In sa wtm_all_bufs.
Proof. unfold wtm_all_bufs. apply in_or_app. right. apply in_or_app. right. left. reflexivity. Qed.
Lemma wtm_in_sb : In sb wtm_all_bufs.
Proof. unfold wtm_all_bufs. apply in_or_app. right. apply in_or_app. right. right. left. reflexivity. Qed.
Lemma wtm_in_vb : In vb wtm_all_bufs.
Proof. unfold wtm_all_bufs. apply in_or_app. right. apply in_or_app. right. right. right. left. reflexivity. Qed.

Lemma wtm_nodup_split :
  NoDup ob0 /\ NoDup ob1 /\ (forall b, In b ob0 -> ~ In b ob1) /\
  (forall b, In b ob0 -> b <> sa /\ b <> sb /\ b <> vb) /\
  (forall b, In b ob1 -> b <> sa /\ b <> sb /\ b <> vb) /\
  sa <> sb /\ sa <> vb /\ sb <> vb.
Proof.
  destruct wtm_lay_parts as (_ & _ & _ & Hnd & _). unfold wtm_all_bufs in Hnd.
  assert (Happ : forall (A : Type) (l1 l2 : list A), NoDup (l1 ++ l2) -> NoDup l1 /\ NoDup l2 /\ forall x, In x l1 -> ~ In x l2).
  { intros A l1. induction l1 as [|x l1 IH]; intros l2 H; [repeat split; [constructor|exact H|intros ? []]|].
    cbn in H. inversion H as [|? ? Hnx H']; subst. destruct (IH l2 H') as (H1 & H2 & H3).
    refine (conj _ (conj H2 _)).
    - constructor; [intros Hin; apply Hnx; apply in_or_app; left; exact Hin|exact H1].
    - intros y [<-|Hy] Hin; [apply Hnx; apply in_or_app; right; exact Hin|exact (H3 y Hy Hin)]. }
  destruct (Happ _ _ _ Hnd) as (H0 & H12 & Hd0).
  destruct (Happ _ _ _ H12) as (H1 & H3 & Hd1).
  inversion H3 as [|? ? Hnsa H3']; subst. inversion H3' as [|? ? Hnsb _]; subst.
  refine (conj H0 (conj H1 (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
  - intros b Hb H1b. apply (Hd0 b Hb). apply in_or_app. left. exact H1b.
  - intros b Hb. repeat split; intros ->; apply (Hd0 _ Hb); apply in_or_app; right; cbn; auto.
  - intros b Hb. repeat split; intros ->; apply (Hd1 _ Hb); cbn; auto.
  - intros ->. apply Hnsa. left. reflexivity.
  - intros ->. apply Hnsa. right. left. reflexivity.
  - intros ->. apply Hnsb. left. reflexivity.
Qed.

Lemma wtm_acc_slot : forall b it, In b wtm_all_bufs -> acc_slot_index (wcfg rs) (mk_smem_slot_ref b 0) it = base b.
Proof.
  intros b it Hb. destruct wtm_lay_parts as (_ & _ & Hdep & _).
  cbn. unfold rs_slot_index. cbn. rewrite (Hdep b Hb), Nat.mod_1_r, Nat.add_0_r. reflexivity.
Qed.

Lemma wtm_mbar0 : forall it, acc_mbar_index (wcfg rs) (mk_mbar_ref 0) it = 0.
Proof.
  intros it. destruct wtm_lay_parts as (Hm & _). cbn. unfold rs_mbar_index. cbn. rewrite Hm, Nat.mod_1_r. reflexivity.
Qed.

Lemma wtm_iss_tr : forall bo tc ob s it p,
  (forall b, In b ob -> In b wtm_all_bufs) ->
  wtm_iss_sb ob s = true ->
  forallb (wiss_okb AR (map base ob)) (wtr rs bo tc it p s) = true.
Proof.
  intros bo tc ob.
  induction s as [pr|op|dd pt sl ww|v pt sl ww|nn|iv lo up st ia b IH|pr a e t eo IHt IHe|c t eo IHt IHe|a b IHa IHb| |lc lb IHl|vc vrs vt ve IHvt IHve]
    using sb_stmt_ind; intros it p Hall H; try discriminate.
  - destruct op; try discriminate. cbn [wtm_iss_sb] in H.
    repeat rewrite andb_true_iff in H. destruct H as (((Ha & Hb) & Hab) & Har).
    unfold op_ref_okb in Ha, Hb. apply andb_prop in Ha as [Ha0 Ha1]. apply andb_prop in Hb as [Hb0 Hb1].
    apply Nat.eqb_eq in Ha0, Hb0. apply nat_in_list_true_iff in Ha1, Hb1.
    destruct desc_a as [? ba sa0], desc_b as [? bb sb0]; cbn in Ha0, Hb0, Ha1, Hb1, Hab; subst.
    unfold wtr. cbn [stmt_trace lower_nvvm_op map forallb]. rewrite andb_true_r.
    unfold wiss_okb. cbn [is_nil negb nodupb forallb]. rewrite Har, !andb_true_r.
    assert (Ea : acc_slot_index (wcfg rs) {| ssr_ptr_ssa := ssr_ptr_ssa; ssr_buf := ba; ssr_stage := 0 |} it = base ba).
    { destruct wtm_lay_parts as (_ & _ & Hdep & _). cbn. unfold rs_slot_index. cbn.
      rewrite (Hdep ba (Hall ba Ha1)), Nat.mod_1_r, Nat.add_0_r. reflexivity. }
    assert (Eb : acc_slot_index (wcfg rs) {| ssr_ptr_ssa := ssr_ptr_ssa0; ssr_buf := bb; ssr_stage := 0 |} it = base bb).
    { destruct wtm_lay_parts as (_ & _ & Hdep & _). cbn. unfold rs_slot_index. cbn.
      rewrite (Hdep bb (Hall bb Hb1)), Nat.mod_1_r, Nat.add_0_r. reflexivity. }
    rewrite Ea, Eb.
    assert (Ne : base ba <> base bb).
    { intros E. apply negb_true_iff, Nat.eqb_neq in Hab. apply Hab.
      exact (wtm_base_inj ba bb (Hall ba Ha1) (Hall bb Hb1) E). }
    assert (Ia : nat_in_list (base ba) (map base ob) = true) by (apply nat_in_list_true_iff, in_map; exact Ha1).
    assert (Ib : nat_in_list (base bb) (map base ob) = true) by (apply nat_in_list_true_iff, in_map; exact Hb1).
    rewrite Ia, Ib. unfold nat_in_list. cbn [existsb orb].
    destruct (Nat.eqb_spec (base ba) (base bb)); [contradiction|].
    destruct (Nat.eqb_spec (base bb) (base ba)); [exfalso; exact (Ne (eq_sym e))|]. reflexivity.
  - cbn [wtm_iss_sb] in H. apply andb_prop in H as [H1 H2].
    unfold wtr in *. cbn [stmt_trace]. rewrite forallb_app, IHa, IHb by assumption. reflexivity.
Qed.

Lemma wtm_rd_tr : forall bo tc s it p,
  wtm_rd_sb s = true ->
  forallb (rd_okb wtm_sa wtm_sb AR) (wtr rs bo tc it p s) = true.
Proof.
  intros bo tc.
  induction s as [pr|op|dd pt sl ww|v pt sl ww|nn|iv lo up st ia b IH|pr a e t eo IHt IHe|c t eo IHt IHe|a b IHa IHb| |lc lb IHl|vc vrs vt ve IHvt IHve]
    using sb_stmt_ind; intros it p H.
  all: try (apply forallb_forall; intros x Hx; unfold rd_okb; apply orb_true_intro; left;
            exact (proj1 (forallb_forall _ _) (scx_tr rs [] AR bo tc _ it p H) x Hx)).
  - destruct op;
      try (apply forallb_forall; intros x Hx; unfold rd_okb; apply orb_true_intro; left;
           exact (proj1 (forallb_forall _ _) (scx_tr rs [] AR bo tc _ it p H) x Hx)).
    cbn [wtm_rd_sb] in H. repeat rewrite andb_true_iff in H. destruct H as ((Hs & Hb) & Har).
    apply Nat.eqb_eq in Hs. destruct src_slot as [? b0 s0]; cbn in Hs, Hb; subst.
    unfold no_ar in Har. cbn [forallb] in Har. rewrite andb_true_r in Har.
    unfold wtr. cbn [stmt_trace lower_nvvm_op flat_map forallb]. rewrite ?andb_true_r.
    apply andb_true_intro. split.
    + unfold rd_okb, stg, wtm_sa, wtm_sb. apply orb_true_intro. right.
      destruct wtm_lay_parts as (_ & _ & Hdep & _).
      apply orb_true_iff in Hb as [Hb|Hb]; apply Nat.eqb_eq in Hb; subst.
      * cbn. unfold rs_slot_index. cbn. rewrite (Hdep sa wtm_in_sa), Nat.mod_1_r, Nat.add_0_r, Nat.eqb_refl. reflexivity.
      * cbn. unfold rs_slot_index. cbn. rewrite (Hdep sb wtm_in_sb), Nat.mod_1_r, Nat.add_0_r, Nat.eqb_refl, orb_true_r. reflexivity.
    + unfold rd_okb, is_scx. rewrite Har. reflexivity.
  - cbn [wtm_rd_sb] in H. apply andb_prop in H as [H1 H2].
    unfold wtr in *. cbn [stmt_trace]. rewrite forallb_app, IHa, IHb by assumption. reflexivity.
Qed.

Lemma wtm_ref_tr : forall bo tc ob s it p,
  (forall b, In b ob -> In b wtm_all_bufs) ->
  ref_sb ob AR 0 s = true ->
  forallb (st_okb AR (map base ob)) (wtr rs bo tc it p s) = true /\
  written (wtr rs bo tc it p s) = map base (st_bufs s).
Proof.
  intros bo tc ob.
  induction s as [pr|op|dd pt sl ww|v pt sl ww|nn|iv lo up st ia b IH|pr a e t eo IHt IHe|c t eo IHt IHe|a b IHa IHb| |lc lb IHl|vc vrs vt ve IHvt IHve]
    using sb_stmt_ind; intros it p Hall H.
  all: try (pose proof (scx_tr rs [] AR bo tc _ it p H) as S; split;
         [apply forallb_forall; intros x Hx; unfold st_okb; apply orb_true_intro; left; exact (proj1 (forallb_forall _ _) S x Hx)
         |cbn [st_bufs map]; clear -S; induction (wtr rs bo tc it p _) as [|y l IHl]; [reflexivity|];
          cbn in S |- *; apply andb_prop in S as [S1 S2];
          destruct y; try discriminate; destruct r; try discriminate; exact (IHl S2)]).
  - destruct op;
      try (pose proof (scx_tr rs [] AR bo tc _ it p H) as S; split;
           [apply forallb_forall; intros x Hx; unfold st_okb; apply orb_true_intro; left; exact (proj1 (forallb_forall _ _) S x Hx)
           |cbn [st_bufs map]; clear -S; induction (wtr rs bo tc it p _) as [|y l IHl]; [reflexivity|];
            cbn in S |- *; apply andb_prop in S as [S1 S2];
            destruct y; try discriminate; destruct r; try discriminate; exact (IHl S2)]).
    cbn [ref_sb] in H. apply andb_prop in H as [Hr Hv].
    unfold op_ref_okb in Hr. apply andb_prop in Hr as [Hs0 Hb]. apply Nat.eqb_eq in Hs0. apply nat_in_list_true_iff in Hb.
    destruct dst_slot as [? b0 s0]; cbn in Hs0, Hb; subst.
    assert (E : acc_slot_index (wcfg rs) {| ssr_ptr_ssa := ssr_ptr_ssa; ssr_buf := b0; ssr_stage := 0 |} it = base b0).
    { destruct wtm_lay_parts as (_ & _ & Hdep & _). cbn. unfold rs_slot_index. cbn.
      rewrite (Hdep b0 (Hall b0 Hb)), Nat.mod_1_r, Nat.add_0_r. reflexivity. }
    unfold wtr. cbn [stmt_trace lower_nvvm_op flat_map]. rewrite app_nil_r, E. split.
    + rewrite forallb_app. apply andb_true_intro. split.
      * apply forallb_forall. intros x Hx. apply in_map_iff in Hx as (y & <- & Hy). unfold st_okb, is_scx.
        apply orb_true_intro. left. unfold no_ar in Hv. exact (proj1 (forallb_forall _ _) Hv y Hy).
      * cbn [forallb]. rewrite andb_true_r. unfold st_okb. apply orb_true_intro. right.
        apply nat_in_list_true_iff, in_map. exact Hb.
    + unfold written. rewrite flat_map_app. cbn [flat_map st_bufs map]. rewrite app_nil_r.
      match goal with |- ?l ++ _ = _ => replace l with (@nil slot_id) end; [reflexivity|].
      clear. induction (map fst (smem_store_words w0 ws)) as [|y l IHl]; [reflexivity|exact IHl].
  - cbn [ref_sb] in H. apply andb_prop in H as [H1 H2].
    destruct (IHa it (p ++ [0]) Hall H1) as [A1 W1]. destruct (IHb it (p ++ [1]) Hall H2) as [A2 W2].
    unfold wtr in *. cbn [stmt_trace st_bufs]. split.
    + rewrite forallb_app, A1, A2. reflexivity.
    + unfold written in *. rewrite flat_map_app, W1, W2, map_app. reflexivity.
Qed.

Lemma wtm_st_full : forall bo tc ob s it p,
  (forall b, In b ob -> In b wtm_all_bufs) ->
  wtm_st_okb ob s = true ->
  forallb (st_okb AR (map base ob)) (wtr rs bo tc it p s) = true /\
  NoDup (written (wtr rs bo tc it p s)) /\
  incl (map base ob) (written (wtr rs bo tc it p s)).
Proof.
  intros bo tc ob s it p Hall H. unfold wtm_st_okb, ref_okb' in H.
  repeat rewrite andb_true_iff in H. destruct H as ((Hr & Hnd) & Hc).
  destruct (wtm_ref_tr bo tc ob s it p Hall Hr) as [A W]. rewrite W. split; [exact A|]. split.
  - apply nodup_map_inj; [apply nodupb_NoDup'; exact Hnd|]. intros x y Hx Hy E.
    exact (wtm_base_inj x y (Hall x (st_bufs_in ob AR s 0 x Hr Hx)) (Hall y (st_bufs_in ob AR s 0 y Hr Hy)) E).
  - intros z Hz. apply in_map_iff in Hz as (b & <- & Hb).
    apply in_map, nat_in_list_true_iff. exact (proj1 (forallb_forall _ _) Hc b Hb).
Qed.

Lemma wtm_tma_iss_tr : forall bo tc t ca cb it p,
  wtr rs bo tc it p (s_tma_issue sa sb t ca cb) = tma_iss_acts wtm_sa wtm_sb.
Proof.
  intros bo tc t ca cb it p. unfold wtr, s_tma_issue, tma_iss_acts.
  cbn [stmt_trace lower_nvvm_op flat_map map app].
  destruct wtm_lay_parts as (Hm & Ht & Hdep & _).
  unfold wtm_sa, wtm_sb, acc_mbar_index, acc_slot_index, wcfg, ring_spec_cfg, rs_mbar_index, rs_slot_index; cbn.
  rewrite Hm, Nat.mod_1_r, Ht, (Hdep sa wtm_in_sa), (Hdep sb wtm_in_sb), !Nat.mod_1_r, !Nat.add_0_r.
  reflexivity.
Qed.

Lemma wtm_try_wait_tr : forall bo tc t b it p,
  wtr rs bo tc it p (s_try_wait t b) = [ActMbarTryWait 0 0 b false].
Proof.
  intros bo tc t b it p. unfold wtr, s_try_wait. cbn [stmt_trace lower_nvvm_op map].
  rewrite wtm_mbar0. reflexivity.
Qed.

Lemma wtm_one_role_sound : forall k, wtm_okb k = true -> forall bo tc,
  bridge_safe (wst0 wtm_n) (solo (wtm_trace bo tc k)) /\ thread_settled (wtm_trace bo tc k).
Proof.
  intros k Hk bo tc.
  unfold wtm_okb in Hk. repeat rewrite andb_true_iff in Hk. destruct Hk as ((_ & Hini) & Ht).
  destruct wtm_nodup_split as (Hnd0 & Hnd1 & Hd01 & Ha0 & Ha1 & Hsab & Hsav & Hsbv).
  assert (Hnd0' : NoDup wtm_ob0) by (apply nodup_map_inj; [exact Hnd0|intros x y Hx Hy; exact (wtm_base_inj x y (wtm_in_all0 x Hx) (wtm_in_all0 y Hy))]).
  assert (Hnd1' : NoDup wtm_ob1) by (apply nodup_map_inj; [exact Hnd1|intros x y Hx Hy; exact (wtm_base_inj x y (wtm_in_all1 x Hx) (wtm_in_all1 y Hy))]).
  assert (Hvs' : wtm_vs < wtm_n) by (apply wtm_slot_lt, wtm_in_vb).
  assert (Hsa' : wtm_sa < wtm_n) by (apply wtm_slot_lt, wtm_in_sa).
  assert (Hsb' : wtm_sb < wtm_n) by (apply wtm_slot_lt, wtm_in_sb).
  assert (Hsav' : wtm_sa <> wtm_vs) by (intros E; apply Hsav, (wtm_base_inj _ _ wtm_in_sa wtm_in_vb E)).
  assert (Hsbv' : wtm_sb <> wtm_vs) by (intros E; apply Hsbv, (wtm_base_inj _ _ wtm_in_sb wtm_in_vb E)).
  assert (Hsab' : wtm_sa <> wtm_sb) by (intros E; apply Hsab, (wtm_base_inj _ _ wtm_in_sa wtm_in_sb E)).
  assert (Hob0' : forall s, In s wtm_ob0 -> s < wtm_n /\ s <> wtm_vs /\ stg wtm_sa wtm_sb s = false).
  { intros s Hs. apply in_map_iff in Hs as (b & <- & Hb). destruct (Ha0 b Hb) as (B1 & B2 & B3).
    refine (conj (wtm_slot_lt b (wtm_in_all0 b Hb)) (conj _ _)).
    - intros E. apply B3, (wtm_base_inj _ _ (wtm_in_all0 b Hb) wtm_in_vb E).
    - unfold stg. apply orb_false_iff. split; apply Nat.eqb_neq; intros E;
        [apply B1, (wtm_base_inj _ _ (wtm_in_all0 b Hb) wtm_in_sa E)
        |apply B2, (wtm_base_inj _ _ (wtm_in_all0 b Hb) wtm_in_sb E)]. }
  assert (Hob1' : forall s, In s wtm_ob1 -> s < wtm_n /\ s <> wtm_vs /\ stg wtm_sa wtm_sb s = false).
  { intros s Hs. apply in_map_iff in Hs as (b & <- & Hb). destruct (Ha1 b Hb) as (B1 & B2 & B3).
    refine (conj (wtm_slot_lt b (wtm_in_all1 b Hb)) (conj _ _)).
    - intros E. apply B3, (wtm_base_inj _ _ (wtm_in_all1 b Hb) wtm_in_vb E).
    - unfold stg. apply orb_false_iff. split; apply Nat.eqb_neq; intros E;
        [apply B1, (wtm_base_inj _ _ (wtm_in_all1 b Hb) wtm_in_sa E)
        |apply B2, (wtm_base_inj _ _ (wtm_in_all1 b Hb) wtm_in_sb E)]. }
  assert (Hdisj' : forall s, In s wtm_ob0 -> ~ In s wtm_ob1).
  { intros s H0 H1. apply in_map_iff in H0 as (b0 & <- & Hb0). apply in_map_iff in H1 as (b1 & E & Hb1).
    pose proof (wtm_base_inj b1 b0 (wtm_in_all1 b1 Hb1) (wtm_in_all0 b0 Hb0) E). subst. exact (Hd01 b0 Hb0 Hb1). }
  set (t := wtm_tile k).
  set (mk_c := fun p => mk_wtma_chunk
    (wtr rs bo tc (fst p) (snd p ++ [0; 1; 0]) (wtmt_h0_iss t))
    (wtr rs bo tc (fst p) (snd p ++ [0; 1; 1; 1; 1; 0]) (wtmt_h0_rd t))
    (wtr rs bo tc (fst p) (snd p ++ [0; 1; 1; 1; 1; 1; 1; 1; 1; 0]) (wtmt_h0_tpre t))
    (wtr rs bo tc (fst p) (snd p ++ [0; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 0]) (wtmt_h0_st t))
    (wtr rs bo tc (fst p) (snd p ++ [1; 1; 0]) (wtmt_h1_iss t))
    (wtr rs bo tc (fst p) (snd p ++ [1; 1; 1; 1; 1; 0]) (wtmt_h1_rd t))
    (wtr rs bo tc (fst p) (snd p ++ [1; 1; 1; 1; 1; 1; 1; 1; 1; 0]) (wtmt_h1_tpre t))
    (wtr rs bo tc (fst p) (snd p ++ [1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 0]) (wtmt_h1_st t))).
  set (mk_t := fun i =>
    let p := [1; i] in
    mk_wtma_tile
      (wtr rs bo tc i (p ++ [0; 0]) (wtmt_pre t))
      (wtr rs bo tc i (p ++ [0; 1; 1; 1; 1; 0]) (wtmt_rd0 t))
      (wtr rs bo tc i (p ++ [0; 1; 1; 1; 1; 1; 1; 1; 0]) (wtmt_tpre1 t))
      (wtr rs bo tc i (p ++ [0; 1; 1; 1; 1; 1; 1; 1; 1; 1; 0]) (wtmt_st0 t))
      (map (fun c => mk_c (c, p ++ [1; 0; c])) (seq i (tc (p ++ [1; 0]) - i)))
      (wtr rs bo tc i (p ++ [1; 1; 0; 1; 0]) (wtmt_lh0_iss t))
      (wtr rs bo tc i (p ++ [1; 1; 0; 1; 1; 1; 1; 0]) (wtmt_lh0_rd t))
      (wtr rs bo tc i (p ++ [1; 1; 0; 1; 1; 1; 1; 1; 1; 1; 1; 0]) (wtmt_lh0_st t))
      (wtr rs bo tc i (p ++ [1; 1; 1; 0; 1; 0]) (wtmt_lh1_iss t))
      (wtr rs bo tc i (p ++ [1; 1; 1; 1; 1; 1; 1; 1; 0]) (wtmt_epi t))).
  set (ts := map mk_t (seq 0 (tc [1]))).
  assert (Etr : wtm_trace bo tc k = wtma_prog wtm_vs wtm_sa wtm_sb (wtr rs bo tc 0 [0; 0] (wtm_init_pre k)) ts).
  { unfold wtm_trace, wtma_prog, wtm_prog, wtm_init_stmt, s_mbar_init, sbar.
    change (stmt_trace T128 bo tc (wcfg rs) [0] false) with (wtr rs bo tc).
    unfold wtr at 1. cbn [stmt_trace lower_nvvm_op flat_map map app].
    rewrite wtm_mbar0, Nat.sub_0_r. change (stmt_trace T128 bo tc (wcfg rs) [0] false) with (wtr rs bo tc).
    assert (Hcomb : forall (T : Type) (F : T -> nat -> list epoch_action) (g : nat -> T) k0 a0,
      concat (map (fun q => F (snd q) (fst q)) (combine (seq a0 k0) (map g (seq a0 k0)))) = concat (map (fun i => F (g i) i) (seq a0 k0))).
    { intros T F g k0. induction k0 as [|k0 IH]; intros a0; [reflexivity|]. cbn [seq map combine concat fst snd]. f_equal. apply IH. }
    unfold ts. rewrite length_map, length_seq, Hcomb.
    change (ActMbarInit 0 0 1 :: ActFenceMbarInit 0 :: wbar :: ?X) with ([ActMbarInit 0 0 1; ActFenceMbarInit 0; wbar] ++ X).
    rewrite <- !app_assoc. f_equal. f_equal. f_equal. apply map_ext.
    intros i. unfold wtm_tile_body, wtma_tile_acts, mk_t, s_wf, s_commit, s_wait, s_fence, sbar.
    unfold wtr at 1. cbn [stmt_trace lower_nvvm_op flat_map map app wtt_pre wtt_rd0 wtt_tpre1 wtt_st0 wtt_chunks wtt_lh0_iss wtt_lh0_rd wtt_lh0_st wtt_lh1_iss wtt_epi].
    change (stmt_trace T128 bo tc (wcfg rs) [0] false) with (wtr rs bo tc).
    rewrite !wtm_tma_iss_tr, !wtm_try_wait_tr, !(wtm_acc_slot vb _ wtm_in_vb), ?Nat.sub_0_r.
    fold wtm_vs. fold t.
    assert (Ecs : concat (map (fun c => wtr rs bo tc c ((([1; i] ++ [1]) ++ [0]) ++ [c]) (wtm_chunk_body sa sb t))
                               (seq i (tc (([1; i] ++ [1]) ++ [0]) - i))) =
                  concat (map (wtma_chunk_acts wtm_sa wtm_sb) (map (fun c => mk_c (c, [1; i] ++ [1; 0; c])) (seq i (tc ([1; i] ++ [1; 0]) - i))))).
    { rewrite map_map. rewrite <- !app_assoc. f_equal. apply map_ext. intros c.
      unfold wtm_chunk_body, wtma_chunk_acts, mk_c, s_wf, s_commit, s_wait, s_fence, sbar.
      unfold wtr at 1. cbn [stmt_trace lower_nvvm_op flat_map map app wtc_h0_iss wtc_h0_rd wtc_h0_tpre wtc_h0_st wtc_h1_iss wtc_h1_rd wtc_h1_tpre wtc_h1_st fst snd].
      change (stmt_trace T128 bo tc (wcfg rs) [0] false) with (wtr rs bo tc).
      rewrite !wtm_tma_iss_tr, !wtm_try_wait_tr. unfold wfen, wbar, threads_sum.
      repeat (rewrite <- ?app_assoc; cbn [fold_right T128 Nat.add app]). reflexivity. }
    unfold wfen, wbar, threads_sum in Ecs |- *.
    repeat (rewrite <- ?app_assoc in Ecs |- *; cbn [fold_right T128 Nat.add app] in Ecs |- *).
    rewrite Ecs. repeat (rewrite <- ?app_assoc; cbn [app snd]). reflexivity. }
  rewrite Etr.
  apply (wtma_prog_one_role wtm_n wtm_vs wtm_sa wtm_sb Hvs' Hsa' Hsb' Hsav' Hsbv' Hsab'
           wtm_ob0 wtm_ob1 Hob0' Hob1' Hdisj' AR).
  - exact (sc_tr rs [] bo tc _ 0 [0; 0] Hini).
  - unfold wtmt_okb in Ht. repeat rewrite andb_true_iff in Ht.
    destruct Ht as ((((((((((((((((H1 & H2) & H3) & H4) & H5) & H6) & H7) & H8) & H9) & H10) & H11) & H12) & H13) & H14) & H15) & H16) & H17).
    unfold ts. apply Forall_forall. intros x Hx. apply in_map_iff in Hx as (i & <- & _).
    unfold wtma_tile_ok, mk_t; cbn.
    refine (conj (epi_tr rs [] bo tc _ i _ H1) (conj (wtm_rd_tr bo tc _ i _ H2)
           (conj (scx_tr rs [] AR bo tc _ i _ H3) (conj (wtm_st_full bo tc ob0 _ i _ wtm_in_all0 H4)
           (conj _ (conj (wtm_iss_tr bo tc ob0 _ i _ wtm_in_all0 H13)
           (conj (wtm_rd_tr bo tc _ i _ H14) (conj (wtm_st_full bo tc ob1 _ i _ wtm_in_all1 H15)
           (conj (wtm_iss_tr bo tc ob1 _ i _ wtm_in_all1 H16) (epi_tr rs [] bo tc _ i _ H17)))))))))).
    apply Forall_forall. intros y Hy. apply in_map_iff in Hy as (c & <- & _).
    unfold wtma_chunk_ok, mk_c; cbn.
    refine (conj (wtm_iss_tr bo tc ob0 _ c _ wtm_in_all0 H5) (conj (wtm_rd_tr bo tc _ c _ H6)
           (conj (scx_tr rs [] AR bo tc _ c _ H7) (conj (wtm_st_full bo tc ob1 _ c _ wtm_in_all1 H8)
           (conj (wtm_iss_tr bo tc ob1 _ c _ wtm_in_all1 H9) (conj (wtm_rd_tr bo tc _ c _ H10)
           (conj (scx_tr rs [] AR bo tc _ c _ H11) (wtm_st_full bo tc ob0 _ c _ wtm_in_all0 H12)))))))).
Qed.
End WtmSound.

Definition wtm_gate (threads : role_id -> nat) (uc : list string) (sig : list (string * string))
    (plan : smem_plan) (k : wtmkernel) : bool :=
  wtm_okb k && vk_ext_okb rs threads uc sig plan (wtm_prog sa sb vb k).

Theorem wtm_gate_one_role : forall threads uc sig plan k, wtm_gate threads uc sig plan k = true ->
  forall bo tc, bridge_safe (wst0 wtm_n) (solo (wtm_trace bo tc k)) /\ thread_settled (wtm_trace bo tc k).
Proof.
  intros threads uc sig plan k H bo tc. apply andb_prop in H as [Hk _].
  assert (Hlay : wtm_lay_okb = true) by (unfold wtm_okb in Hk; repeat rewrite andb_true_iff in Hk; tauto).
  exact (wtm_one_role_sound Hlay k Hk bo tc).
Qed.
End WtmCheck.
