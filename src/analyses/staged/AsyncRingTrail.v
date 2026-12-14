(** * The one-role cp.async ring with a trailing barrier: any depth [ns >= 1] (KCert #1697, #1706 Wave 1)

    AsyncRingOneRole.v proves the read-ahead ring of the [Tf32MmaGemm] composites: one barrier per window, the reads of
    window [w + 1] after it, which needs [ns >= 3].  This file proves the other schedule of a cp.async ring of
    [ns] stages, the one of the split-TF32 (3xTF32) kernel (emit/SplitTf32GemmPrinter.v) at [ns = 2], for every
    [ns >= 1]:

    - prologue: windows [0 .. ns-2], each a group of both its slots or a zero store into each of them and an empty
      group ([pro_ok]);
    - window [w]: the group of window [w + ns - 1] (again [pro_ok]: the printed [scf.if] issues the window or stores
      zeros into its slots), [wait_group (ns-1)], [gpu.barrier], the reads of window [w], [gpu.barrier];
    - after the windows: [wait_group 0], the epilogue's register actions, the tile-end [gpu.barrier].

    The trailing barrier of window [w] orders its reads before the copy of window [w + ns] into the same slots (WAR);
    the barrier after the wait orders the landed copies of window [w] before its reads (RAW).  Every group fills both
    slots of its window (a copy or a zero store), so every slot has a writer before its first read without an
    initialisation of the ring (and without a barrier of its own: the zero stores are ordered by the barrier after
    the next wait).  The trip count and every branch are free per tile.

    [fring_prog_one_role]: [bridge_safe /\ thread_settled] for every such program; [fring_tiles_drained]: after the
    initialisation and after every tile the whole [epoch_state] is [drained]; [fbarrier_needed] and [fwait_needed]
    (review 027 Q4) show on concrete programs at [ns = 2] and [ns = 3] that both barriers of a window and the
    prologue's are needed and that every [wait_group] but the last drain is. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.staged Require Import AsyncEpochBridge AsyncRingOneRole.
Import ListNotations.

Section Trail.
Variable ns : nat.
Hypothesis Hns : 0 < ns.

Local Notation sa := (sa ns).
Local Notation sb := (sb ns).
(** One role of [T] threads; [M] slots: the ring's [2 * ns], and the vote bank (slot [2 * ns]) when [2 * ns < M]. *)
Variable T M : nat.
Hypothesis HT : layout_okb 1 (fun _ => T) = true.
Hypothesis HM : 2 * ns <= M.
Local Notation arun := (arun (2 * ns) M T).
Local Notation rbar := (AsyncRingOneRole.rbar T).
Local Notation pro_ok := (AsyncRingOneRole.pro_ok).

(** The two slots of window [j]. *)
Definition stg (j : nat) (s : slot_id) : Prop := s = sa j \/ s = sb j.

Record ftile : Type := mk_ftile {
  ft_pre : list epoch_action;            (* the tile's register actions before its prologue *)
  ft_pro : nat -> list epoch_action;     (* group of prologue window [st] *)
  ft_np : nat;                           (* the windows of the tile *)
  ft_g : nat -> list epoch_action;       (* group issued in window [w] (window [w + ns - 1]) *)
  ft_r : nat -> list epoch_action;       (* reads of window [w] *)
  ft_ep : list epoch_action              (* the epilogue's register actions *)
}.

Definition fwin_acts (t : ftile) (w : nat) : list epoch_action :=
  ft_g t w ++ [ActCpAsyncWait 0 (ns - 1); rbar] ++ ft_r t w ++ [rbar].

Definition ftile_acts (t : ftile) : list epoch_action :=
  ft_pre t ++ flat_map (ft_pro t) (seq 0 (ns - 1)) ++ flat_map (fwin_acts t) (seq 0 (ft_np t)) ++
  [ActCpAsyncWait 0 0] ++ ft_ep t ++ [rbar].

Definition ftile_ok (t : ftile) : Prop :=
  forallb is_sc (ft_pre t) = true /\ (forall st, st < ns - 1 -> pro_ok ns st (ft_pro t st)) /\
  (forall w, pro_ok ns (w + ns - 1) (ft_g t w) /\ forallb (rd_ok ns w) (ft_r t w) = true) /\
  forallb is_sc (ft_ep t) = true.

(** The register work before the first tile, then the tiles. *)
Definition fring_prog (ini : list epoch_action) (ts : list ftile) : list epoch_action :=
  ini ++ flat_map ftile_acts ts.

(** *** The abstract run *)
Lemma stg_lt : forall j s, stg j s -> s < 2 * ns.
Proof. intros j s H. exact (slot_lt ns Hns j s H). Qed.

(** Slots of windows less than [ns] apart are distinct. *)
Lemma stg_sep : forall i j s, i < j < i + ns -> stg i s -> ~ stg j s.
Proof. intros i j s Hij Hi Hj. exact (slot_sep ns Hns i j s s Hij Hi Hj eq_refl). Qed.

(** The slots of window [lo + length Q] are not in flight while windows [lo ..] are. *)
Lemma next_free {R : slot_id -> Prop} : forall lo Q a s, ainvr ns R lo Q a -> length Q < ns -> stg (lo + length Q) s ->
  nat_in_list s (ainf a) = false.
Proof.
  intros lo Q a s Ha HQ Hs. apply (not_inflight ns Hns lo Q a s Ha). intros i Hi.
  split; intros E; (apply (stg_sep (lo + i) (lo + length Q) s); [lia| |exact Hs]); [left|right]; exact E.
Qed.

(** A zero group of window [lo + length Q]: its two slots become available, and an empty group is in flight. *)
Lemma zgrp_run_at {R : slot_id -> Prop} : forall (R' : slot_id -> Prop) lo Q a,
  ainvr ns R lo Q a -> length Q < ns -> (forall s, R s -> stg (lo + length Q) s \/ R' s) ->
  exists a', arun a (zgrp ns (lo + length Q)) = Some a' /\ ainvr ns R' lo (Q ++ [[]]) a'.
Proof.
  intros R' lo Q a Ha HQ HR. set (j := lo + length Q) in *.
  pose proof (next_free lo Q a (sa j) Ha HQ (or_introl eq_refl)) as Fa.
  pose proof (next_free lo Q a (sb j) Ha HQ (or_intror eq_refl)) as Fb.
  destruct Ha as (Hq & Hp & [Hl Hav] & Hg).
  assert (Fb' : nat_in_list (sb j) (concat (aq a) ++ ap a) = false) by exact Fb.
  eexists. split.
  - unfold zgrp. cbn [AsyncRingOneRole.arun astep]. rewrite Fa.
    replace (sa j <? 2 * ns) with true by (symmetry; apply Nat.ltb_lt; apply (sa_lt ns Hns)). cbn [andb negb].
    unfold ainf. cbn [aq ap]. rewrite Fb'.
    replace (sb j <? 2 * ns) with true by (symmetry; apply Nat.ltb_lt; apply (sb_lt ns Hns)). cbn [andb negb]. reflexivity.
  - unfold ainvr, avok. cbn [aq ap aav]. split; [rewrite Hq, Hp; reflexivity|]. split; [reflexivity|].
    split; [|apply (gat_app1 ns Hns); [exact Hg|intros s []]].
    split; [rewrite !length_set_av; exact Hl|].
    intros s Hs. destruct (Hav s Hs) as [A|[B|C]].
    + left. apply nth_set_av. left. apply nth_set_av. left. exact A.
    + right. left. rewrite concat_app. apply in_or_app. left. exact B.
    + destruct (HR s C) as [[->| ->]|C'].
      * left. apply nth_set_av. left. apply nth_set_av. right. split; [reflexivity|rewrite Hl; apply (sa_lt ns Hns)].
      * left. apply nth_set_av. right. split; [reflexivity|rewrite length_set_av, Hl; apply (sb_lt ns Hns)].
      * right. right. exact C'.
Qed.

(** A [pro_ok] group of window [lo + length Q] fills both its slots: whatever [R] left unknown of them is in flight
    or available after it. *)
Lemma fill_run {R : slot_id -> Prop} : forall (R' : slot_id -> Prop) l lo Q a,
  ainvr ns R lo Q a -> length Q < ns -> pro_ok ns (lo + length Q) l -> (forall s, R s -> stg (lo + length Q) s \/ R' s) ->
  exists a' g, arun a l = Some a' /\ ainvr ns R' lo (Q ++ [g]) a'.
Proof.
  intros R' l lo Q a Ha HQ [(Hgr & Fa & Fb)|(b & Hb & ->)] HR.
  - destruct (grp_run ns Hns T M l lo Q a Ha HQ Hgr) as (a' & g & E & H' & Hin). exists a', g. split; [exact E|].
    destruct H' as (A & B & [C D] & G). split; [exact A|]. split; [exact B|]. split; [|exact G]. split; [exact C|].
    intros s Hs. destruct (D s Hs) as [X|[X|X]]; [left; exact X|right; left; exact X|].
    destruct (HR s X) as [[->| ->]|X']; [| |right; right; exact X'];
      right; left; rewrite concat_app; apply in_or_app; right; cbn; rewrite app_nil_r; apply Hin; assumption.
  - destruct (zgrp_run_at R' lo Q a Ha HQ HR) as (a' & E & H'). exists a', []. split; [|exact H'].
    rewrite arun_app, (scs_run ns T M b a Hb); cbv beta iota. exact E.
Qed.

(** A barrier changes only the vote bank, which the ring's invariant does not mention. *)
Lemma ainvr_abar {R : slot_id -> Prop} : forall lo Q a, ainvr ns R lo Q a -> ainvr ns R lo Q (abar a).
Proof. intros lo Q a H. exact H. Qed.

(** One window from [length Q = ns - 1] groups in flight. *)
Lemma fwin_run {R : slot_id -> Prop} : forall t w Q a, ftile_ok t -> ainvr ns R w Q a -> length Q = ns - 1 ->
  (forall s, R s -> stg (w + ns - 1) s) ->
  exists a' Q', arun a (fwin_acts t w) = Some a' /\ ainvr ns nor (S w) Q' a' /\ length Q' = ns - 1.
Proof.
  intros t w Q a (_ & _ & Hw & _) Ha HL HR. destruct (Hw w) as (Hg & Hr).
  assert (Hj : w + length Q = w + ns - 1) by lia.
  destruct (fill_run nor (ft_g t w) w Q a Ha ltac:(lia) ltac:(rewrite Hj; exact Hg))
    as (a1 & g & E1 & H1).
  { intros s Hs. left. rewrite Hj. exact (HR s Hs). }
  destruct (wait_run ns Hns T M (ns - 1) w (Q ++ [g]) a1 H1) as (a2 & E2 & H2).
  rewrite length_app, HL in H2. cbn [length] in H2. replace (ns - 1 + 1 - (ns - 1)) with 1 in H2 by lia.
  assert (L2 : length (skipn 1 (Q ++ [g])) = ns - 1) by (rewrite length_skipn, length_app, HL; cbn; lia).
  replace (w + 1) with (S w) in H2 by lia.
  assert (E3 : arun (abar a2) (ft_r t w) = Some (abar a2))
    by (apply (reads_run ns Hns T M _ w (skipn 1 (Q ++ [g]))); [exact (ainvr_abar _ _ _ H2)|lia|exact Hr]).
  exists (abar (abar a2)), (skipn 1 (Q ++ [g])). split; [|split; [exact (ainvr_abar _ _ _ (ainvr_abar _ _ _ H2))|exact L2]].
  unfold fwin_acts. change ([ActCpAsyncWait 0 (ns - 1); rbar] ++ ft_r t w ++ [rbar]) with
    ([ActCpAsyncWait 0 (ns - 1)] ++ [rbar] ++ ft_r t w ++ [rbar]).
  rewrite arun_app, E1; cbv beta iota. rewrite arun_app, E2; cbv beta iota. rewrite arun_app, (bar_run ns T M a2); cbv beta iota.
  rewrite arun_app, E3; cbv beta iota. exact (bar_run ns T M (abar a2)).
Qed.

Lemma fwins_run {R : slot_id -> Prop} : forall t np Q a, ftile_ok t -> ainvr ns R 0 Q a -> length Q = ns - 1 ->
  (forall s, R s -> stg (ns - 1) s) ->
  exists (R' : slot_id -> Prop) a' Q', arun a (flat_map (fwin_acts t) (seq 0 np)) = Some a' /\ ainvr ns R' np Q' a' /\
    length Q' = ns - 1 /\ (forall s, R' s -> stg (np + ns - 1) s).
Proof.
  intros t np. induction np as [|np IH]; intros Q a Ht Ha HL HR.
  - exists R, a, Q. split; [reflexivity|]. split; [exact Ha|]. split; [exact HL|]. exact HR.
  - destruct (IH Q a Ht Ha HL HR) as (R1 & a1 & Q1 & E1 & H1 & L1 & HR1).
    destruct (fwin_run t np Q1 a1 Ht H1 L1 HR1) as (a2 & Q2 & E2 & H2 & L2).
    exists nor, a2, Q2. rewrite seq_S, flat_map_app, arun_app, E1; cbv beta iota. cbn [flat_map]. rewrite app_nil_r.
    split; [exact E2|]. split; [exact H2|]. split; [exact L2|]. intros s [].
Qed.

(** At a tile boundary nothing is in flight; what the slots hold is not needed (the prologue and the windows fill
    every slot before its first read). *)
Definition tb (a : astate) : Prop := aq a = [] /\ ap a = [] /\ length (aav a) = 2 * ns.

Definition rpro (m : nat) (s : slot_id) : Prop := pend ns m s \/ stg (ns - 1) s.

Lemma rpro_all : forall s, s < 2 * ns -> rpro 0 s.
Proof.
  intros s Hs. unfold rpro, pend, stg.
  destruct (Nat.lt_ge_cases s ns) as [L|L].
  - destruct (Nat.lt_ge_cases s (ns - 1)) as [L1|L1].
    + left. exists s. split; [lia|]. left. unfold AsyncRingOneRole.sa. rewrite Nat.mod_small by exact L. reflexivity.
    + right. left. unfold AsyncRingOneRole.sa. rewrite Nat.mod_small by lia. lia.
  - destruct (Nat.lt_ge_cases (s - ns) (ns - 1)) as [L1|L1].
    + left. exists (s - ns). split; [lia|]. right. unfold AsyncRingOneRole.sb. rewrite Nat.mod_small by lia. lia.
    + right. right. unfold AsyncRingOneRole.sb. rewrite Nat.mod_small by lia. lia.
Qed.

Lemma tb_ainvr : forall a, tb a -> ainvr ns (rpro 0) 0 [] a.
Proof.
  intros a (Hq & Hp & Hl). split; [exact Hq|]. split; [exact Hp|]. split; [|exact I].
  split; [exact Hl|]. intros s Hs. right. right. exact (rpro_all s Hs).
Qed.

Lemma fpro_run : forall t m a, m <= ns - 1 -> (forall st, st < ns - 1 -> pro_ok ns st (ft_pro t st)) -> tb a ->
  exists a' Q, arun a (flat_map (ft_pro t) (seq 0 m)) = Some a' /\ ainvr ns (rpro m) 0 Q a' /\ length Q = m.
Proof.
  intros t m a. induction m as [|m IH]; intros Hm Hp Ha; [exists a, []; split; [reflexivity|split; [exact (tb_ainvr a Ha)|reflexivity]]|].
  destruct (IH ltac:(lia) Hp Ha) as (a1 & Q & E1 & H1 & L1).
  destruct (fill_run (rpro (S m)) (ft_pro t m) 0 Q a1 H1 ltac:(lia)) as (a2 & g & E2 & H2).
  { rewrite L1. exact (Hp m ltac:(lia)). }
  { intros s [(st & Hst & Y)|Y]; rewrite L1; cbn [Nat.add].
    - destruct (Nat.eq_dec st m) as [->|Hne]; [left; exact Y|right; left; exists st; split; [lia|exact Y]].
    - right. right. exact Y. }
  exists a2, (Q ++ [g]). rewrite seq_S, flat_map_app, arun_app, E1; cbv beta iota. cbn [flat_map Nat.add]. rewrite app_nil_r.
  split; [exact E2|]. split; [exact H2|rewrite length_app, L1; cbn; lia].
Qed.

Lemma ftile_run : forall t a, ftile_ok t -> tb a -> exists a', arun a (ftile_acts t) = Some a' /\ tb a'.
Proof.
  intros t a Ht Ha. pose proof Ht as (Hpre & Hp & _ & Hep).
  destruct (fpro_run t (ns - 1) a ltac:(lia) Hp Ha) as (a1 & Q & E1 & H1 & L1).
  assert (H1' : ainvr ns (stg (ns - 1)) 0 Q a1).
  { apply (ainvr_weak ns (rpro (ns - 1))); [|exact H1]. intros s [(st & Hst & _)|Y]; [lia|exact Y]. }
  destruct (fwins_run t (ft_np t) Q a1 Ht H1' L1 (fun s H => H)) as (R2 & a2 & Q2 & E2 & H2 & L2 & _).
  destruct (wait_run ns Hns T M 0 (ft_np t) Q2 a2 H2) as (a3 & E3 & H3). rewrite Nat.sub_0_r, skipn_all in H3.
  exists (abar a3). split.
  - unfold ftile_acts. rewrite arun_app, (scs_run ns T M _ a Hpre); cbv beta iota. rewrite arun_app, E1; cbv beta iota. rewrite arun_app, E2; cbv beta iota.
    rewrite arun_app, E3; cbv beta iota. rewrite arun_app, (scs_run ns T M _ a3 Hep); cbv beta iota. exact (bar_run ns T M a3).
  - destruct H3 as (A & B & [C _] & _). split; [exact A|split; [exact B|exact C]].
Qed.

Lemma ftiles_run : forall ts a, Forall ftile_ok ts -> tb a -> exists a', arun a (flat_map ftile_acts ts) = Some a' /\ tb a'.
Proof.
  induction ts as [|t ts IH]; intros a Hf Ha; [exists a; split; [reflexivity|exact Ha]|].
  inversion Hf as [|? ? Ht Hf']; subst. cbn [flat_map]. rewrite arun_app.
  destruct (ftile_run t a Ht Ha) as (a1 & E & Ha1). rewrite E; cbv beta iota. exact (IH a1 Hf' Ha1).
Qed.

Lemma fring_run : forall ini ts, forallb is_sc ini = true -> Forall ftile_ok ts ->
  exists a', arun (a0 (2 * ns)) (fring_prog ini ts) = Some a' /\ tb a'.
Proof.
  intros ini ts Hi Hts. unfold fring_prog. rewrite arun_app, (scs_run ns T M ini _ Hi); cbv beta iota.
  apply ftiles_run; [exact Hts|]. split; [reflexivity|]. split; [reflexivity|]. cbn [aav a0]. apply repeat_length.
Qed.

Theorem fring_prog_bridge_safe : forall ini ts, forallb is_sc ini = true -> Forall ftile_ok ts ->
  bridge_safe (ring_st0g M T) (solo (fring_prog ini ts)).
Proof.
  intros ini ts Hi Hts. apply (arun_bridge_safe (2 * ns) M T HT HM).
  destruct (fring_run ini ts Hi Hts) as (a' & E & _). rewrite E. discriminate.
Qed.

(** Review 026 Q1: after the initialisation and after every tile the full monitor state is [drained]. *)
Theorem fring_tiles_drained : forall ini ts, forallb is_sc ini = true -> Forall ftile_ok ts ->
  exists st, run_actions (ring_st0g M T) (fring_prog ini ts) = Some st /\ drained (2 * ns) M T st.
Proof.
  intros ini ts Hi Hts. destruct (fring_run ini ts Hi Hts) as (a' & E & (A & B & _)).
  destruct (arun_sim _ _ _ HT HM _ _ _ _ (ring_ok_init _ _ _) (abs_rel_init _ _ _) E) as (st & S & H & Hb).
  exists st. split; [exact S|]. eapply drained_of_abs; eauto.
Qed.

(** *** Settled between the threads of the role *)

(** Settled but for stores into the slots [Y] and a read of the vote bank (slot [2 * ns]: the vote of the previous
    tile, ordered before the next store into the bank by the barriers of the next tile). *)
Definition wset (Y : slot_id -> Prop) (t : thread_sync) : Prop :=
  (forall s, In s (ts_w t) -> Y s) /\ (forall s, In s (ts_r t) -> s = 2 * ns) /\
  ts_m t = [] /\ ts_f t = false /\ ts_fm t = false /\ ts_a t = [] /\ ts_e t = [] /\ ts_l t = false.

(** The stores of the prologue windows before [m]. *)
Definition pks (m : nat) (s : slot_id) : Prop := exists j, j < m /\ stg j s.

Lemma wset_mono : forall (Y Y' : slot_id -> Prop) t, (forall s, Y s -> Y' s) -> wset Y t -> wset Y' t.
Proof. intros Y Y' t H (Hw & R). split; [intros s Hs; exact (H s (Hw s Hs))|exact R]. Qed.

Lemma settled_wset : forall Y t, settled_at t -> wset Y t.
Proof. intros Y t (A & B & C & D & E & F & G & H). split; [rewrite A; intros s []|]. split; [rewrite B; intros s []|]. repeat split; assumption. Qed.

Lemma nso_false : forall w s, ~ In s w -> no_slot_of w [s] = true.
Proof.
  intros w s H. unfold no_slot_of. cbn. rewrite andb_true_r. destruct (nat_in_list s w) eqn:E; [|reflexivity].
  apply nat_in_list_true_iff in E. contradiction.
Qed.

(** A [pro_ok] group of window [j], from a state whose stores [Y] are outside the window's slots, is settled: its
    copies, or its two zero stores, which join the stores. *)
Lemma fgrp_settle : forall (Y : slot_id -> Prop) j l, (forall s, Y s -> ~ stg j s) -> pro_ok ns j l ->
  runs_to (wset Y) (wset (fun s => Y s \/ stg j s)) l.
Proof.
  intros Y j l HY [[(b & -> & Hb & _) _]|(b & Hb & ->)].
  - apply runs_to_app with (Q := wset Y).
    + clear -Hb HY Hns. induction b as [|x b IH]; [intros t Ht; exists t; split; [reflexivity|exact Ht]|].
      change (x :: b) with ([x] ++ b). apply runs_to_app with (Q := wset Y); [|apply IH; intros y Hy; exact (Hb y (or_intror Hy))].
      destruct (Hb x (or_introl eq_refl)) as [Hx|(s & -> & Hs)].
      * apply scs_settle. cbn. rewrite Hx. reflexivity.
      * intros [w rd mb f fm ar ae l cp wg bk] (Hw & Hr & Hm & Hf & Hfm & Ha & He & Hl). cbn in Hw, Hr, Hm, Hf, Hfm, Ha, He, Hl. subst.
        cbn [settle_run settle_step]. rewrite (nso_false w s (fun H => HY s (Hw s H) Hs)).
        rewrite (no_slot_rd ns rd s Hr (sab_ne2 ns Hns j s Hs)). eexists. split; [reflexivity|].
        split; [exact Hw|split; [exact Hr|repeat split]].
    + intros [w rd mb f fm ar ae l cp wg bk] Ht. eexists. split; [reflexivity|].
      exact (wset_mono Y _ _ (fun s H => or_introl H) Ht).
  - apply runs_to_app with (Q := wset Y); [apply scs_settle; exact Hb|].
    intros [w rd mb f fm ar ae l cp wg bk] (Hw & Hr & Hm & Hf & Hfm & Ha & He & Hl). cbn in Hw, Hr, Hm, Hf, Hfm, Ha, He, Hl. subst.
    unfold zgrp. cbn [settle_run settle_step].
    rewrite (nso_false w (sa j) (fun H => HY _ (Hw _ H) (or_introl eq_refl))).
    assert (E : no_slot_of (sa j :: w) [sb j] = true).
    { apply nso_false. intros [H|H]; [exact (sa_sb ns Hns j j H)|exact (HY _ (Hw _ H) (or_intror eq_refl))]. }
    rewrite (no_slot_rd ns rd (sa j) Hr (sab_ne2 ns Hns j (sa j) (or_introl eq_refl))).
    cbn [andb negb]. cbn [settle_step].
    rewrite E, (no_slot_rd ns rd (sb j) Hr (sab_ne2 ns Hns j (sb j) (or_intror eq_refl))). cbn. eexists. split; [reflexivity|].
    split; [|split; [exact Hr|repeat split]]. cbn. intros s [<-|[<-|H]]; [right; right; reflexivity|right; left; reflexivity|left; exact (Hw s H)].
Qed.

Lemma true_wait : forall k, runs_to (fun _ => True) (fun _ => True) [ActCpAsyncWait 0 k].
Proof. intros k. apply (runs_to_weaken (fun _ => True) _ (fun _ => True)); auto. apply wait_settle. Qed.

Lemma fwin_settle : forall (Y : slot_id -> Prop) t w, ftile_ok t -> (forall s, Y s -> ~ stg (w + ns - 1) s) ->
  runs_to (wset Y) settled_at (fwin_acts t w).
Proof.
  intros Y t w (_ & _ & Hw & _) HY. destruct (Hw w) as (Hg & Hr). unfold fwin_acts.
  change ([ActCpAsyncWait 0 (ns - 1); rbar] ++ ft_r t w ++ [rbar]) with ([ActCpAsyncWait 0 (ns - 1)] ++ [rbar] ++ ft_r t w ++ [rbar]).
  apply runs_to_app with (Q := fun _ => True).
  { apply (runs_to_weaken (wset Y) _ (wset (fun s => Y s \/ stg (w + ns - 1) s))); auto. exact (fgrp_settle Y _ _ HY Hg). }
  apply runs_to_app with (Q := fun _ => True); [apply true_wait|].
  apply runs_to_app with (Q := settled_at); [exact (bar_settle T)|].
  apply runs_to_app with (Q := rd_at); [exact (runs_to_weaken rd_at _ rd_at _ _ settled_rd (fun _ H => H) (reads_settle ns _ _ Hr))|].
  apply (runs_to_weaken (fun _ => True) _ settled_at); auto. exact (bar_settle T).
Qed.

Lemma fpro_settle : forall m t, m <= ns - 1 -> (forall st, st < ns - 1 -> pro_ok ns st (ft_pro t st)) ->
  runs_to (wset (pks 0)) (wset (pks m)) (flat_map (ft_pro t) (seq 0 m)).
Proof.
  intros m t Hm Hp. apply (runs_to_seq ns Hns (fun i => wset (pks i))). intros st Hst.
  apply (runs_to_weaken (wset (pks st)) _ (wset (fun s => pks st s \/ stg st s))); auto.
  - intros u. apply wset_mono. intros s [(j & Hj & Y)|Y]; [exists j; split; [lia|exact Y]|exists st; split; [lia|exact Y]].
  - apply fgrp_settle; [|exact (Hp st ltac:(lia))]. intros s (j & Hj & Y). exact (stg_sep j st s ltac:(lia) Y).
Qed.

Lemma ftile_settle : forall t, ftile_ok t -> runs_to (wset (fun _ => False)) settled_at (ftile_acts t).
Proof.
  intros t Ht. pose proof Ht as (Hpre & Hp & _ & Hep). unfold ftile_acts.
  apply runs_to_app with (Q := wset (fun _ => False)); [apply scs_settle; exact Hpre|].
  apply runs_to_app with (Q := wset (pks (ns - 1))).
  { apply (runs_to_weaken (wset (pks 0)) _ (wset (pks (ns - 1)))); auto.
    - intros u. apply wset_mono. intros s [].
    - exact (fpro_settle (ns - 1) t ltac:(lia) Hp). }
  apply runs_to_app with (Q := wset (pks (ns - 1))).
  { destruct (ft_np t) as [|np]; [intros u Hu; exists u; split; [reflexivity|exact Hu]|].
    rewrite <- (Nat.add_1_l np), seq_app, flat_map_app. cbn [seq flat_map]. rewrite app_nil_r.
    apply runs_to_app with (Q := settled_at).
    - apply (fwin_settle (pks (ns - 1)) t 0 Ht). intros s (j & Hj & Y). exact (stg_sep j (0 + ns - 1) s ltac:(lia) Y).
    - apply (runs_to_weaken settled_at _ settled_at); auto; [apply settled_wset|].
      apply runs_to_loop. intros w. apply (runs_to_weaken (wset (fun _ => False)) _ settled_at); auto; [apply settled_wset|].
      apply (fwin_settle (fun _ => False) t w Ht). intros s []. }
  apply runs_to_app with (Q := fun _ => True); [apply (runs_to_weaken (fun _ => True) _ (fun _ => True)); auto; apply true_wait|].
  apply runs_to_app with (Q := fun _ => True); [apply scs_settle; exact Hep|].
  apply (runs_to_weaken (fun _ => True) _ settled_at); auto. exact (bar_settle T).
Qed.

Theorem fring_prog_settled : forall ini ts, forallb is_sc ini = true -> Forall ftile_ok ts -> thread_settled (fring_prog ini ts).
Proof.
  intros ini ts Hi Hts. apply (runs_settled (wset (fun _ => False))). unfold fring_prog.
  apply runs_to_app with (Q := wset (fun _ => False)); [apply (runs_to_weaken (wset (fun _ => False)) _ (wset (fun _ => False))); [apply settled_wset|auto|apply scs_settle; exact Hi]|].
  induction Hts as [|t ts Ht Hts IH]; [intros u Hu; exists u; split; [reflexivity|exact Hu]|].
  cbn [flat_map]. apply runs_to_app with (Q := wset (fun _ => False)); [|exact IH].
  apply (runs_to_weaken (wset (fun _ => False)) _ settled_at); [auto|apply settled_wset|exact (ftile_settle t Ht)].
Qed.

(** The one-role route of review 027 for the trailing-barrier ring: [bridge_safe] and [thread_settled] for every
    oracle and every depth [ns >= 1]. *)
Theorem fring_prog_one_role : forall ini ts, forallb is_sc ini = true -> Forall ftile_ok ts ->
  bridge_safe (ring_st0g M T) (solo (fring_prog ini ts)) /\ thread_settled (fring_prog ini ts).
Proof. intros ini ts Hi Hts. split; [exact (fring_prog_bridge_safe ini ts Hi Hts)|exact (fring_prog_settled ini ts Hi Hts)]. Qed.


(** *** Voting tiles (#1706 Wave 1: the split kernel's guard vote)

    A tile followed by the block vote of evaluation [gen] on the vote bank (slot [2 * ns], [2 * ns < M]) and the
    register work of the branch on the decision (the epilogue or the exact fallback), as [TVote] of
    AsyncRingOneRole.  The tile ends with a barrier, which orders the previous vote's readers before the store. *)
Inductive fitem : Type := FTile (t : ftile) | FVote (t : ftile) (w gen : nat) (tl : list epoch_action).

Definition fitem_acts (i : fitem) : list epoch_action :=
  match i with
  | FTile t => ftile_acts t
  | FVote t w gen tl => ftile_acts t ++ vote_acts ns T w gen ++ tl
  end.

Definition fitem_ok (i : fitem) : Prop :=
  match i with
  | FTile t => ftile_ok t
  | FVote t w gen tl => ftile_ok t /\ w * 32 = T /\ 2 * ns < M /\ forallb is_sc tl = true
  end.

(** The evaluations of the voting tiles, in program order, are at least [lo] and increase. *)
Fixpoint fgens_ok (lo : nat) (its : list fitem) : Prop :=
  match its with
  | [] => True
  | FVote _ _ gen _ :: r => lo <= gen /\ fgens_ok (S gen) r
  | FTile _ :: r => fgens_ok lo r
  end.

Definition fring_items (ini : list epoch_action) (its : list fitem) : list epoch_action :=
  ini ++ flat_map fitem_acts its.

Definition fbody (t : ftile) : list epoch_action :=
  ft_pre t ++ flat_map (ft_pro t) (seq 0 (ns - 1)) ++ flat_map (fwin_acts t) (seq 0 (ft_np t)) ++
  [ActCpAsyncWait 0 0] ++ ft_ep t.

Lemma ftile_acts_body : forall t, ftile_acts t = fbody t ++ [rbar].
Proof. intros t. unfold ftile_acts, fbody. rewrite <- !app_assoc. reflexivity. Qed.

Lemma nv_flat : forall (f : nat -> list epoch_action) l, (forall x, In x l -> forallb novote (f x) = true) ->
  forallb novote (flat_map f l) = true.
Proof.
  intros f l H. induction l as [|x l IH]; [reflexivity|]. cbn [flat_map]. rewrite forallb_app, (H x (or_introl eq_refl)).
  cbn [andb]. apply IH. intros y Hy. exact (H y (or_intror Hy)).
Qed.

Lemma fbody_novote : forall t, ftile_ok t -> forallb novote (fbody t) = true.
Proof.
  intros t (Hpre & Hp & Hw & Hep). unfold fbody. rewrite !forallb_app.
  rewrite (novote_of is_sc _ novote_sc Hpre), (novote_of is_sc _ novote_sc Hep).
  rewrite (nv_flat (ft_pro t)) by (intros st Hst; apply in_seq in Hst; exact (novote_pro ns st _ (Hp st ltac:(lia)))).
  rewrite (nv_flat (fwin_acts t)); [reflexivity|]. intros w _. destruct (Hw w) as (Hg & Hr). unfold fwin_acts.
  rewrite !forallb_app, (novote_pro ns _ _ Hg), (novote_of _ _ (novote_rd ns w) Hr). reflexivity.
Qed.

(** After a tile the bank is barrier-ordered and otherwise unchanged. *)
Lemma ftile_av : forall t a a', ftile_ok t -> arun a (ftile_acts t) = Some a' -> av a' = vbar (av a).
Proof.
  intros t a a' Ht E. rewrite ftile_acts_body, arun_app in E.
  destruct (arun a (fbody t)) as [a1|] eqn:E1; [|discriminate]. rewrite bar_run in E. injection E as <-.
  cbn [abar av]. destruct (novote_run ns T M _ a a1 (fbody_novote t Ht) E1) as [-> | ->]; [reflexivity|apply vbar_idem].
Qed.

Lemma fitems_run : forall its a glo, Forall fitem_ok its -> fgens_ok glo its -> vlo glo (av a) -> tb a ->
  exists a', arun a (flat_map fitem_acts its) = Some a' /\ tb a'.
Proof.
  induction its as [|i its IH]; intros a glo Hf Hg Hv Ha; [exists a; split; [reflexivity|exact Ha]|].
  inversion Hf as [|? ? Hi Hf']; subst. cbn [flat_map]. rewrite arun_app.
  destruct i as [t|t w gen tl]; cbn [fitem_ok fitem_acts fgens_ok] in Hi, Hg |- *.
  - destruct (ftile_run t a Hi Ha) as (a1 & E & Ha1). rewrite E; cbv beta iota.
    apply (IH a1 glo Hf' Hg); [rewrite (ftile_av t a a1 Hi E); exact (vlo_bar _ _ Hv)|exact Ha1].
  - destruct Hi as (Ht & Hw & HM' & Htl). destruct Hg as [Hl Hg].
    destruct (ftile_run t a Ht Ha) as (a1 & E & Ha1). rewrite arun_app, E; cbv beta iota.
    pose proof (ftile_av t a a1 Ht E) as Hav1.
    assert (A1 : abar a1 = a1) by (destruct a1 as [q p v x]; unfold abar; cbn [av] in Hav1 |- *; rewrite Hav1, vbar_idem; reflexivity).
    rewrite arun_app.
    replace (arun a1 (vote_acts ns T w gen)) with (arun (abar a1) (vote_acts ns T w gen)) by (rewrite A1; reflexivity).
    rewrite (vote_run ns Hns T M a1 w gen glo Hw HM' Hl); [|rewrite Hav1; exact (vlo_bar _ _ Hv)].
    cbv beta iota. rewrite (scs_run ns T M tl _ Htl).
    apply (IH _ (S gen) Hf' Hg); [cbn; lia|]. destruct Ha1 as (A & B & C). split; [exact A|split; [exact B|exact C]].
Qed.

Theorem fring_items_bridge_safe : forall ini its, forallb is_sc ini = true -> Forall fitem_ok its -> fgens_ok 0 its ->
  bridge_safe (ring_st0g M T) (solo (fring_items ini its)).
Proof.
  intros ini its Hi Hits Hg. apply (arun_bridge_safe (2 * ns) M T HT HM). unfold fring_items.
  rewrite arun_app, (scs_run ns T M ini _ Hi); cbv beta iota.
  destruct (fitems_run its (a0 (2 * ns)) 0 Hits Hg I) as (a' & E & _).
  - split; [reflexivity|]. split; [reflexivity|]. cbn [aav a0]. apply repeat_length.
  - rewrite E. discriminate.
Qed.

Lemma fitem_settle : forall i, fitem_ok i -> runs_to (wset (fun _ => False)) (wset (fun _ => False)) (fitem_acts i).
Proof.
  intros [t|t wv gen tl] H; cbn [fitem_ok fitem_acts] in *.
  { apply (runs_to_weaken (wset (fun _ => False)) _ settled_at); [auto|apply settled_wset|exact (ftile_settle t H)]. }
  destruct H as (Ht & _ & _ & Htl). apply runs_to_app with (Q := settled_at); [exact (ftile_settle t Ht)|].
  apply runs_to_app with (Q := wset (fun _ => False)); [|apply scs_settle; exact Htl].
  settled_start. unfold vote_acts, AsyncRingOneRole.rbar. cbn [settle_run settle_step]. cbn. eexists. split; [reflexivity|].
  split; [intros s []|]. split; [intros s [<-|[]]; reflexivity|]. repeat split.
Qed.

Theorem fring_items_settled : forall ini its, forallb is_sc ini = true -> Forall fitem_ok its ->
  thread_settled (fring_items ini its).
Proof.
  intros ini its Hi Hits. apply (runs_settled (wset (fun _ => False))). unfold fring_items.
  apply runs_to_app with (Q := wset (fun _ => False)); [apply (runs_to_weaken (wset (fun _ => False)) _ (wset (fun _ => False))); [apply settled_wset|auto|apply scs_settle; exact Hi]|].
  induction Hits as [|i its Hi' Hits IH]; [intros u Hu; exists u; split; [reflexivity|exact Hu]|].
  cbn [flat_map]. apply runs_to_app with (Q := wset (fun _ => False)); [exact (fitem_settle i Hi')|exact IH].
Qed.

(** The trailing-barrier ring with the block vote of the split kernel: [bridge_safe] and [thread_settled]. *)
Theorem fring_items_one_role : forall ini its, forallb is_sc ini = true -> Forall fitem_ok its -> fgens_ok 0 its ->
  bridge_safe (ring_st0g M T) (solo (fring_items ini its)) /\ thread_settled (fring_items ini its).
Proof.
  intros ini its Hi Hits Hg. split; [exact (fring_items_bridge_safe ini its Hi Hits Hg)|exact (fring_items_settled ini its Hi Hits)].
Qed.

(** *** Single trailing-barrier ring tile with a per-window block vote (#1706 Wave 2)

    Each window [w] issues window [w + ns - 1], waits for window [w], takes the RAW barrier,
    reads window [w] to compute the guard ([fw_r1]), takes a CTA-wide block vote at generation [w]
    on the vote bank (slot [2 * ns]), reads window [w] in the vote's tail ([fw_r2], e.g. MMAs + epilogue
    or fallback), and takes the trailing WAR barrier. *)
Record fwv_tile : Type := mk_fwv_tile {
  fw_pre : list epoch_action;
  fw_pro : nat -> list epoch_action;
  fw_np : nat;
  fw_g : nat -> list epoch_action;
  fw_r1 : nat -> list epoch_action;
  fw_warps : nat;
  fw_r2 : nat -> list epoch_action;
  fw_ep : list epoch_action }.

Definition fwv_win_acts (t : fwv_tile) (w : nat) : list epoch_action :=
  fw_g t w ++ [ActCpAsyncWait 0 (ns - 1); rbar] ++ fw_r1 t w ++
  vote_acts ns T (fw_warps t) w ++ fw_r2 t w ++ [rbar].

Definition fwv_tile_acts (t : fwv_tile) : list epoch_action :=
  fw_pre t ++ flat_map (fw_pro t) (seq 0 (ns - 1)) ++ flat_map (fwv_win_acts t) (seq 0 (fw_np t)) ++
  [ActCpAsyncWait 0 0] ++ fw_ep t ++ [rbar].

Definition wsb_ok (w : nat) (l : list epoch_action) : Prop :=
  exists pre post, l = pre ++ [ActGenericWrite 0 (AsyncRingOneRole.sb ns w)] ++ post /\
    forallb is_sc pre = true /\ forallb is_sc post = true.

Inductive r2_ok (w : nat) : list epoch_action -> Prop :=
| R2Base : forall r, forallb (rd_ok ns w) r = true -> r2_ok w r
| R2Reuse : forall p wr rd,
    r2_ok w p -> wsb_ok w wr -> forallb (rd_ok ns w) rd = true ->
    r2_ok w (p ++ [rbar] ++ wr ++ [rbar] ++ rd).

Definition fwv_tile_ok (t : fwv_tile) : Prop :=
  forallb is_sc (fw_pre t) = true /\
  (forall st, st < ns - 1 -> pro_ok ns st (fw_pro t st)) /\
  fw_warps t * 32 = T /\ 2 * ns < M /\
  (forall w, pro_ok ns (w + ns - 1) (fw_g t w) /\
             forallb (rd_ok ns w) (fw_r1 t w) = true /\
             r2_ok w (fw_r2 t w)) /\
  forallb is_sc (fw_ep t) = true.

Lemma set_av_id : forall l s, nth s l false = true -> set_av l s = l.
Proof.
  induction l as [|x l IH]; intros [|s] H; cbn in H |- *; try discriminate; [subst; reflexivity|f_equal; apply IH; exact H].
Qed.

Lemma wsb_run : forall w Q a l, ainvr ns nor (S w) Q a -> length Q < ns -> wsb_ok w l ->
  arun a l = Some a.
Proof.
  intros w Q a l Ha HL (pre & post & -> & Hpre & Hpost).
  rewrite arun_app, (scs_run ns T M pre a Hpre); cbv beta iota.
  set (s := AsyncRingOneRole.sb ns w).
  assert (Hlt : s < 2 * ns) by (apply (sb_lt ns Hns)).
  assert (Hni : nat_in_list s (ainf a) = false).
  { apply (not_inflight ns Hns (S w) Q a s Ha). intros i Hi.
    split; apply (slot_sep ns Hns w (S w + i) s); auto; lia. }
  assert (Hav : nth s (aav a) false = true).
  { destruct Ha as (Hq & Hp & [_ Hav] & _). destruct (Hav s Hlt) as [Ht|[Hin|[]]]; [exact Ht|].
    exfalso. assert (E : nat_in_list s (ainf a) = true).
    { apply nat_in_list_true_iff. unfold ainf. rewrite Hq, Hp, app_nil_r. exact Hin. }
    congruence. }
  rewrite arun_app. cbn [AsyncRingOneRole.arun astep].
  rewrite (proj2 (Nat.ltb_lt _ _) Hlt), Hni. cbn [negb andb].
  rewrite (set_av_id _ _ Hav). destruct a as [aq0 ap0 aav0 av0].
  exact (scs_run ns T M post _ Hpost).
Qed.

Lemma r2_run : forall w Q a l, ainvr ns nor (S w) Q a -> length Q < ns -> vlo (S w) (av a) -> r2_ok w l ->
  exists a', arun a l = Some a' /\ ainvr ns nor (S w) Q a' /\ vlo (S w) (av a').
Proof.
  intros w Q a l Ha HL Hv Hr. generalize dependent a.
  induction Hr as [r Hr|p wr rd Hp IH Hwr Hrd]; intros a Ha Hv.
  - exists a. split; [exact (reads_run ns Hns T M r w Q a Ha HL Hr)|split; [exact Ha|exact Hv]].
  - destruct (IH a Ha Hv) as (a1 & E1 & Ha1 & Hv1).
    pose proof (ainvr_abar _ _ _ Ha1) as Ha2.
    pose proof (wsb_run w Q (abar a1) wr Ha2 HL Hwr) as E2.
    pose proof (ainvr_abar _ _ _ Ha2) as Ha3.
    pose proof (reads_run ns Hns T M rd w Q (abar (abar a1)) Ha3 HL Hrd) as E3.
    exists (abar (abar a1)).
    split.
    + rewrite arun_app, E1; cbv beta iota.
      rewrite arun_app, (bar_run ns T M a1); cbv beta iota.
      rewrite arun_app, E2; cbv beta iota.
      rewrite arun_app, (bar_run ns T M (abar a1)); cbv beta iota.
      exact E3.
    + split; [exact Ha3|apply vlo_bar; apply vlo_bar; exact Hv1].
Qed.

Lemma fwv_win_run {R : slot_id -> Prop} : forall t w Q a, fwv_tile_ok t ->
  ainvr ns R w Q a -> length Q = ns - 1 -> (forall s, R s -> stg (w + ns - 1) s) -> vlo w (av a) ->
  exists a' Q', arun a (fwv_win_acts t w) = Some a' /\ ainvr ns nor (S w) Q' a' /\ length Q' = ns - 1 /\ vlo (S w) (av a').
Proof.
  intros t w Q a (_ & _ & Hwrp & HM' & Hw & _) Ha HL HR Hv. destruct (Hw w) as (Hg & Hr1 & Hr2).
  assert (Hj : w + length Q = w + ns - 1) by lia.
  destruct (fill_run nor (fw_g t w) w Q a Ha ltac:(lia) ltac:(rewrite Hj; exact Hg)) as (a1 & g & E1 & H1).
  { intros s Hs. left. rewrite Hj. exact (HR s Hs). }
  assert (Hav1 : av a1 = av a \/ av a1 = vbar (av a)).
  { apply (novote_run ns T M (fw_g t w) a a1); [|exact E1]. destruct Hg as [(Hgr & _ & _)|(b & Hb & ->)].
    - exact (novote_grp ns _ _ Hgr).
    - rewrite forallb_app, (novote_of is_sc _ novote_sc Hb). reflexivity. }
  destruct (wait_run ns Hns T M (ns - 1) w (Q ++ [g]) a1 H1) as (a2 & E2 & H2).
  assert (Hav2 : av a2 = av a1).
  { cbn [AsyncRingOneRole.arun astep] in E2. injection E2 as <-. reflexivity. }
  rewrite length_app, HL in H2. cbn [length] in H2. replace (ns - 1 + 1 - (ns - 1)) with 1 in H2 by lia.
  assert (L2 : length (skipn 1 (Q ++ [g])) = ns - 1) by (rewrite length_skipn, length_app, HL; cbn; lia).
  replace (w + 1) with (S w) in H2 by lia.
  assert (E3 : arun (abar a2) (fw_r1 t w) = Some (abar a2))
    by (apply (reads_run ns Hns T M _ w (skipn 1 (Q ++ [g]))); [exact (ainvr_abar _ _ _ H2)|lia|exact Hr1]).
  assert (Hv2 : vlo w (av a2)).
  { rewrite Hav2. destruct Hav1 as [->| ->]; [exact Hv|exact (vlo_bar _ _ Hv)]. }
  pose proof (vote_run ns Hns T M a2 (fw_warps t) w w Hwrp HM' (le_n w) Hv2) as E4.
  set (a3 := mk_astate (aq a2) (ap a2) (aav a2) (Some (w, true, true))).
  assert (H3 : ainvr ns nor (S w) (skipn 1 (Q ++ [g])) a3) by exact H2.
  destruct (r2_run w (skipn 1 (Q ++ [g])) a3 (fw_r2 t w) H3 ltac:(lia) ltac:(cbn; lia) Hr2) as (a4 & E5 & H4 & Hv4).
  exists (abar a4), (skipn 1 (Q ++ [g])).
  split; [|split; [exact (ainvr_abar _ _ _ H4)|split; [exact L2|exact (vlo_bar _ _ Hv4)]]].
  unfold fwv_win_acts.
  change ([ActCpAsyncWait 0 (ns - 1); rbar] ++ fw_r1 t w ++ vote_acts ns T (fw_warps t) w ++ fw_r2 t w ++ [rbar])
    with ([ActCpAsyncWait 0 (ns - 1)] ++ [rbar] ++ fw_r1 t w ++ vote_acts ns T (fw_warps t) w ++ fw_r2 t w ++ [rbar]).
  rewrite arun_app, E1; cbv beta iota. rewrite arun_app, E2; cbv beta iota.
  rewrite arun_app, (bar_run ns T M a2); cbv beta iota.
  rewrite arun_app, E3; cbv beta iota.
  rewrite arun_app, E4; cbv beta iota.
  change (mk_astate (aq a2) (ap a2) (aav a2) (Some (w, true, true))) with a3.
  rewrite arun_app, E5; cbv beta iota.
  exact (bar_run ns T M a4).
Qed.

Lemma fwv_wins_run {R : slot_id -> Prop} : forall t np Q a, fwv_tile_ok t ->
  ainvr ns R 0 Q a -> length Q = ns - 1 -> (forall s, R s -> stg (ns - 1) s) -> vlo 0 (av a) ->
  exists (R' : slot_id -> Prop) a' Q', arun a (flat_map (fwv_win_acts t) (seq 0 np)) = Some a' /\
    ainvr ns R' np Q' a' /\ length Q' = ns - 1 /\ (forall s, R' s -> stg (np + ns - 1) s) /\ vlo np (av a').
Proof.
  intros t np. induction np as [|np IH]; intros Q a Ht Ha HL HR Hv.
  - exists R, a, Q. cbn [seq flat_map Nat.add].
    split; [reflexivity|split; [exact Ha|split; [exact HL|split; [exact HR|exact Hv]]]].
  - destruct (IH Q a Ht Ha HL HR Hv) as (R1 & a1 & Q1 & E1 & H1 & L1 & HR1 & Hv1).
    destruct (fwv_win_run t np Q1 a1 Ht H1 L1 HR1 Hv1) as (a2 & Q2 & E2 & H2 & L2 & Hv2).
    exists nor, a2, Q2. rewrite seq_S, flat_map_app, arun_app, E1; cbv beta iota. cbn [flat_map]. rewrite app_nil_r.
    split; [exact E2|split; [exact H2|split; [exact L2|split; [intros s []|exact Hv2]]]].
Qed.

Lemma fwv_prog_bridge_safe : forall ini t, forallb is_sc ini = true -> fwv_tile_ok t ->
  bridge_safe (ring_st0g M T) (solo (ini ++ fwv_tile_acts t)).
Proof.
  intros ini t Hi Ht. apply (arun_bridge_safe (2 * ns) M T HT HM).
  pose proof Ht as (Hpre & Hp & _ & _ & _ & Hep).
  assert (Htb0 : tb (a0 (2 * ns))) by (split; [reflexivity|split; [reflexivity|apply repeat_length]]).
  destruct (fpro_run (mk_ftile (fw_pre t) (fw_pro t) (fw_np t) (fw_g t) (fw_r1 t) (fw_ep t)) (ns - 1) (a0 (2 * ns)) ltac:(lia) Hp Htb0)
    as (a1 & Q & E1 & H1 & L1).
  cbn [ft_pro] in E1.
  assert (Hav1 : av a1 = None).
  { assert (Hn : forallb novote (flat_map (fw_pro t) (seq 0 (ns - 1))) = true).
    { apply forallb_forall. intros x Hx. apply in_flat_map in Hx as (st & Hst & Hx). apply in_seq in Hst.
      destruct (Hp st ltac:(lia)) as [(Hgr & _ & _)|(b & Hb & Eb)].
      - pose proof (novote_grp ns _ _ Hgr) as N. rewrite forallb_forall in N. exact (N x Hx).
      - rewrite Eb in Hx. apply in_app_or in Hx as [Hx|Hx].
        + pose proof (novote_of is_sc _ novote_sc Hb) as N. rewrite forallb_forall in N. exact (N x Hx).
        + destruct Hx as [<-|[<-|[<-|[]]]]; reflexivity. }
    destruct (novote_run ns T M (flat_map (fw_pro t) (seq 0 (ns - 1))) (a0 (2 * ns)) a1 Hn E1) as [H|H]; rewrite H; reflexivity. }
  assert (H1' : ainvr ns (stg (ns - 1)) 0 Q a1).
  { apply (ainvr_weak ns (rpro (ns - 1))); [|exact H1]. intros s [(st & Hst & _)|Y]; [lia|exact Y]. }
  destruct (fwv_wins_run t (fw_np t) Q a1 Ht H1' L1 (fun s H => H) ltac:(rewrite Hav1; exact I))
    as (R2 & a2 & Q2 & E2 & H2 & L2 & _ & _).
  destruct (wait_run ns Hns T M 0 (fw_np t) Q2 a2 H2) as (a3 & E3 & _).
  unfold fwv_tile_acts.
  rewrite arun_app, (scs_run ns T M ini _ Hi); cbv beta iota.
  rewrite arun_app, (scs_run ns T M _ _ Hpre); cbv beta iota.
  rewrite arun_app, E1; cbv beta iota.
  rewrite arun_app, E2; cbv beta iota.
  rewrite arun_app, E3; cbv beta iota.
  rewrite arun_app, (scs_run ns T M _ a3 Hep); cbv beta iota.
  rewrite (bar_run ns T M a3). discriminate.
Qed.

Lemma rd_lt_settle : forall l j, forallb (rd_ok ns j) l = true ->
  runs_to (fun u => ts_w u = [] /\ (forall s, In s (ts_r u) -> s < 2 * ns) /\
                    ts_m u = [] /\ ts_f u = false /\ ts_fm u = false /\ ts_a u = [] /\ ts_e u = [] /\ ts_l u = false)
          (fun u => ts_w u = [] /\ (forall s, In s (ts_r u) -> s < 2 * ns) /\
                    ts_m u = [] /\ ts_f u = false /\ ts_fm u = false /\ ts_a u = [] /\ ts_e u = [] /\ ts_l u = false) l.
Proof.
  induction l as [|x l IH]; intros j H; [intros u Hu; exists u; split; [reflexivity|exact Hu]|].
  cbn in H. apply andb_prop in H as [Hx Hl]. change (x :: l) with ([x] ++ l).
  apply runs_to_app with (Q := fun u => ts_w u = [] /\ (forall s, In s (ts_r u) -> s < 2 * ns) /\
                    ts_m u = [] /\ ts_f u = false /\ ts_fm u = false /\ ts_a u = [] /\ ts_e u = [] /\ ts_l u = false);
    [|exact (IH j Hl)].
  intros [w rd mb f fm ar ae lk cp wg bk] (Hw & Hr & Hm & Hf & Hfm & Ha & He & Hlk).
  cbn in Hw, Hr, Hm, Hf, Hfm, Ha, He, Hlk. subst.
  destruct x; try discriminate; try destruct r; try discriminate; cbn [settle_run settle_step].
  - cbn in Hx. apply orb_prop in Hx as [Hx|Hx]; apply Nat.eqb_eq in Hx; subst.
    + eexists. split; [reflexivity|]. cbn. repeat split. intros s [<-|Hs]; [apply (sa_lt ns Hns)|exact (Hr s Hs)].
    + eexists. split; [reflexivity|]. cbn. repeat split. intros s [<-|Hs]; [apply (sb_lt ns Hns)|exact (Hr s Hs)].
  - eexists. split; [reflexivity|]. cbn. repeat split. exact Hr.
  - eexists. split; [reflexivity|]. cbn. repeat split. exact Hr.
Qed.

Lemma wsb_settle : forall w l, wsb_ok w l -> runs_to settled_at (fun _ => True) l.
Proof.
  intros w l (pre & post & -> & Hpre & Hpost).
  apply runs_to_app with (Q := settled_at); [apply scs_settle; exact Hpre|].
  apply runs_to_app with (Q := fun _ => True); [|apply scs_settle; exact Hpost].
  intros [w0 rd0 mb0 f0 fm0 ar0 ae0 lk0 cp0 wg0 bk0] (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8).
  cbn in E1, E2, E3, E4, E5, E6, E7, E8. subst. cbn [settle_run settle_step]. eexists. split; [reflexivity|exact I].
Qed.

Lemma r2_settle : forall w l, r2_ok w l -> runs_to rd_at rd_at l.
Proof.
  intros w l Hr. induction Hr as [r Hr|p wr rd Hp IH Hwr Hrd].
  - exact (reads_settle ns r w Hr).
  - apply runs_to_app with (Q := rd_at); [exact IH|].
    apply runs_to_app with (Q := settled_at); [apply (runs_to_weaken (fun _ => True) _ settled_at); auto; exact (bar_settle T)|].
    apply runs_to_app with (Q := fun _ => True); [exact (wsb_settle w wr Hwr)|].
    apply runs_to_app with (Q := rd_at).
    { apply (runs_to_weaken (fun _ => True) _ settled_at); [auto|intros u (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8); repeat split; assumption|exact (bar_settle T)]. }
    exact (reads_settle ns rd w Hrd).
Qed.

Lemma fwv_win_settle : forall (Y : slot_id -> Prop) t w, fwv_tile_ok t -> (forall s, Y s -> ~ stg (w + ns - 1) s) ->
  runs_to (wset Y) settled_at (fwv_win_acts t w).
Proof.
  intros Y t w (_ & _ & _ & _ & Hw & _) HY. destruct (Hw w) as (Hg & Hr1 & Hr2). unfold fwv_win_acts.
  change ([ActCpAsyncWait 0 (ns - 1); rbar] ++ fw_r1 t w ++ vote_acts ns T (fw_warps t) w ++ fw_r2 t w ++ [rbar])
    with ([ActCpAsyncWait 0 (ns - 1)] ++ [rbar] ++ fw_r1 t w ++ vote_acts ns T (fw_warps t) w ++ fw_r2 t w ++ [rbar]).
  apply runs_to_app with (Q := fun _ => True).
  { apply (runs_to_weaken (wset Y) _ (wset (fun s => Y s \/ stg (w + ns - 1) s))); auto. exact (fgrp_settle Y _ _ HY Hg). }
  apply runs_to_app with (Q := fun _ => True); [apply true_wait|].
  apply runs_to_app with (Q := settled_at); [exact (bar_settle T)|].
  set (P := fun u => ts_w u = [] /\ (forall s, In s (ts_r u) -> s < 2 * ns) /\
                     ts_m u = [] /\ ts_f u = false /\ ts_fm u = false /\ ts_a u = [] /\ ts_e u = [] /\ ts_l u = false).
  apply runs_to_app with (Q := P).
  { apply (runs_to_weaken P _ P); [intros [w0 rd0 mb0 f0 fm0 ar0 ae0 lk0 cp0 wg0 bk0] (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8); cbn in *; subst; repeat split; intros ? []|auto|exact (rd_lt_settle _ w Hr1)]. }
  apply runs_to_app with (Q := rd_at).
  { intros [w0 rd0 mb0 f0 fm0 ar0 ae0 lk0 cp0 wg0 bk0] (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8).
    cbn in E1, E2, E3, E4, E5, E6, E7, E8. subst.
    unfold vote_acts, AsyncRingOneRole.rbar. set (vb := 2 * ns).
    cbn [settle_run settle_step].
    rewrite (nso_false rd0 vb (fun Hin => ltac:(pose proof (E2 _ Hin); subst vb; lia))).
    cbn. eexists. split; [reflexivity|]. repeat split. }
  apply runs_to_app with (Q := rd_at); [exact (r2_settle w _ Hr2)|].
  apply (runs_to_weaken (fun _ => True) _ settled_at); auto. exact (bar_settle T).
Qed.

Lemma fwv_tile_settle : forall t, fwv_tile_ok t -> runs_to (wset (fun _ => False)) settled_at (fwv_tile_acts t).
Proof.
  intros t Ht. pose proof Ht as (Hpre & Hp & _ & _ & _ & Hep). unfold fwv_tile_acts.
  apply runs_to_app with (Q := wset (fun _ => False)); [apply scs_settle; exact Hpre|].
  apply runs_to_app with (Q := wset (pks (ns - 1))).
  { apply (runs_to_weaken (wset (pks 0)) _ (wset (pks (ns - 1)))); auto.
    - intros u. apply wset_mono. intros s [].
    - exact (fpro_settle (ns - 1) (mk_ftile (fw_pre t) (fw_pro t) (fw_np t) (fw_g t) (fw_r1 t) (fw_ep t)) ltac:(lia) Hp). }
  apply runs_to_app with (Q := wset (pks (ns - 1))).
  { destruct (fw_np t) as [|np]; [intros u Hu; exists u; split; [reflexivity|exact Hu]|].
    rewrite <- (Nat.add_1_l np), seq_app, flat_map_app. cbn [seq flat_map]. rewrite app_nil_r.
    apply runs_to_app with (Q := settled_at).
    - apply (fwv_win_settle (pks (ns - 1)) t 0 Ht). intros s (j & Hj & Y). exact (stg_sep j (0 + ns - 1) s ltac:(lia) Y).
    - apply (runs_to_weaken settled_at _ settled_at); auto; [apply settled_wset|].
      apply runs_to_loop. intros w. apply (runs_to_weaken (wset (fun _ => False)) _ settled_at); auto; [apply settled_wset|].
      apply (fwv_win_settle (fun _ => False) t w Ht). intros s []. }
  apply runs_to_app with (Q := fun _ => True); [apply (runs_to_weaken (fun _ => True) _ (fun _ => True)); auto; apply true_wait|].
  apply runs_to_app with (Q := fun _ => True); [apply scs_settle; exact Hep|].
  apply (runs_to_weaken (fun _ => True) _ settled_at); auto. exact (bar_settle T).
Qed.

Theorem fwv_prog_one_role : forall ini t, forallb is_sc ini = true -> fwv_tile_ok t ->
  bridge_safe (ring_st0g M T) (solo (ini ++ fwv_tile_acts t)) /\ thread_settled (ini ++ fwv_tile_acts t).
Proof.
  intros ini t Hi Ht. split; [exact (fwv_prog_bridge_safe ini t Hi Ht)|].
  apply (runs_settled (wset (fun _ => False))).
  apply runs_to_app with (Q := wset (fun _ => False)).
  - apply (runs_to_weaken (wset (fun _ => False)) _ (wset (fun _ => False))); [apply settled_wset|auto|apply scs_settle; exact Hi].
  - apply (runs_to_weaken (wset (fun _ => False)) _ settled_at); [auto|apply settled_wset|exact (fwv_tile_settle t Ht)].
Qed.

End Trail.

(** ** Negative theorems (review 027 Q4): the barriers and the waits are needed

    A concrete program: every group full, reads of both slots, two tiles (one with two windows, one with none), at
    [ns = 2] (the split-TF32 kernel) and [ns = 3]. *)
Definition fneg_tile (ns np : nat) : ftile :=
  mk_ftile [] (fun st => iss [sa ns st; sb ns st]) np (fun w => iss [sa ns (w + ns - 1); sb ns (w + ns - 1)]) (rds ns) [].
Definition fneg_prog (ns : nat) : list epoch_action := fring_prog ns 128 [] [fneg_tile ns 2; fneg_tile ns 0].

Lemma fneg_tile_ok : forall ns np, 0 < ns -> ftile_ok ns (fneg_tile ns np).
Proof.
  intros ns np Hns. unfold ftile_ok, fneg_tile. cbn [ft_pro ft_np ft_g ft_r ft_ep].
  split; [reflexivity|]. split; [intros st _; left; split; [apply (iss_grp_ok ns Hns); right; right; right; left; reflexivity|split; cbn; auto]|].
  split; [intros w; split; [left; split; [apply (iss_grp_ok ns Hns); right; right; right; left; reflexivity|split; cbn; auto]|apply rds_ok]|].
  reflexivity.
Qed.

(** The positive theorems apply to these programs. *)
Corollary fneg_prog_one_role : forall ns, 0 < ns ->
  bridge_safe (ring_st0 (2 * ns)) (solo (fneg_prog ns)) /\ thread_settled (fneg_prog ns).
Proof.
  intros ns Hns. apply (fring_prog_one_role ns Hns 128 (2 * ns) layout_128 (le_n _)); [reflexivity|].
  constructor; [apply fneg_tile_ok; exact Hns|constructor; [apply fneg_tile_ok; exact Hns|constructor]].
Qed.

(** The trailing barrier of a tile's last window is followed by [wait_group 0]; the tile-end barrier orders its
    reads too. *)
Definition last_trail (l : list epoch_action) (k : nat) : bool :=
  match nth_error l (S k) with Some (ActCpAsyncWait _ 0) => true | _ => false end.

Definition fbar_checks (ns : nat) : bool :=
  forallb (fun k => if last_trail (fneg_prog ns) k then negb (settle_fails (del_at k (fneg_prog ns)))
                    else settle_fails (del_at k (fneg_prog ns)))
    (removelast (ixs is_bar (fneg_prog ns) 0)).
Definition fwait_checks (ns : nat) : bool :=
  forallb (fun k => solo_err (ring_st0 (2 * ns)) (del_at k (fneg_prog ns)) &&
                    solo_err (ring_st0 (2 * ns)) (underwait_at k (fneg_prog ns)))
          (removelast (ixs is_wait (fneg_prog ns) 0)).

(** (1) Deleting a barrier after a window's [wait_group], the trailing barrier of a window another window follows,
    the prologue's... (every barrier but the last, and but the trailing barrier of a tile's last window) leaves the
    list unsettled between the role's threads: the barrier after the wait orders the reads after the copies the wait
    retired (RAW), the trailing barrier orders the reads before the next window's copy into their slots (WAR), and
    the tile-end barrier orders the last copies the drain retired before the next tile's prologue.  Deleting the
    trailing barrier of a tile's last window leaves the list settled: the tile-end barrier orders its reads. *)
Theorem fbarrier_needed : forall ns, ns = 2 \/ ns = 3 ->
  forall k, In k (removelast (ixs is_bar (fneg_prog ns) 0)) ->
  (last_trail (fneg_prog ns) k = false -> settle_run thread_sync0 (del_at k (fneg_prog ns)) = None) /\
  (last_trail (fneg_prog ns) k = true -> thread_settled (del_at k (fneg_prog ns))).
Proof.
  intros ns Hns k Hk.
  assert (C : fbar_checks ns = true) by (destruct Hns as [->| ->]; vm_compute; reflexivity).
  unfold fbar_checks in C. rewrite forallb_forall in C. specialize (C k Hk). unfold settle_fails in C.
  unfold thread_settled. split; intros L; rewrite L in C;
    destruct (settle_run thread_sync0 (del_at k (fneg_prog ns))); try discriminate; reflexivity.
Qed.

(** (2) Deleting any [wait_group] but the last tile's drain, or waiting for one group fewer, makes the epoch monitor
    reach an error in a schedule: a read of a slot whose copy is in flight, or a copy into one. *)
Theorem fwait_needed : forall ns, ns = 2 \/ ns = 3 ->
  forall k, In k (removelast (ixs is_wait (fneg_prog ns) 0)) ->
  ~ bridge_safe (ring_st0 (2 * ns)) (solo (del_at k (fneg_prog ns))) /\
  ~ bridge_safe (ring_st0 (2 * ns)) (solo (underwait_at k (fneg_prog ns))).
Proof.
  intros ns Hns k Hk.
  assert (C : fwait_checks ns = true) by (destruct Hns as [->| ->]; vm_compute; reflexivity).
  unfold fwait_checks in C. rewrite forallb_forall in C. specialize (C k Hk). apply andb_prop in C as [C1 C2].
  split; apply solo_err_not_safe; assumption.
Qed.
