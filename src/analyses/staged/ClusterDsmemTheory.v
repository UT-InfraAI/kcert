(** * General Hopper Thread-Block Cluster & Cross-CTA DSMEM Theory (Phase 4A)

    Derived geometry, address injectivity, phase-invariant, race-freedom,
    cross-CTA barrier visibility, disjoint remote-store safety, and 2-CTA
    compatibility proofs over the minimal ISA specification in
    [Kcert.Spec.target.PtxClusterDsmem].

    All theorems are closed under the global context (zero custom axioms). *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.target Require Import PtxClusterWf PtxClusterPremises PtxClusterDsmem.
Import ListNotations.

(** * 1. Cluster Geometry Reflection, Rank Injectivity, and Grid Divisibility *)

Lemma is_pow2_cluster_sizeb_spec : forall n,
  is_pow2_cluster_sizeb n = true <-> is_pow2_cluster_size n.
Proof.
  intros n. unfold is_pow2_cluster_sizeb, is_pow2_cluster_size.
  rewrite !orb_true_iff, !Nat.eqb_eq. tauto.
Qed.

Lemma valid_hopper_cluster_dimsb_spec : forall d,
  valid_hopper_cluster_dimsb d = true <-> valid_hopper_cluster_dims d.
Proof.
  intros d. unfold valid_hopper_cluster_dimsb, valid_hopper_cluster_dims.
  rewrite !andb_true_iff, !Nat.leb_le. tauto.
Qed.

Lemma valid_hopper_pow2_cluster_dimsb_spec : forall d,
  valid_hopper_pow2_cluster_dimsb d = true <-> valid_hopper_pow2_cluster_dims d.
Proof.
  intros d. unfold valid_hopper_pow2_cluster_dimsb, valid_hopper_pow2_cluster_dims.
  rewrite andb_true_iff, valid_hopper_cluster_dimsb_spec, is_pow2_cluster_sizeb_spec. tauto.
Qed.

Lemma valid_portable_cluster_dimsb_spec : forall d,
  valid_portable_cluster_dimsb d = true <-> valid_portable_cluster_dims d.
Proof.
  intros d. unfold valid_portable_cluster_dimsb, valid_portable_cluster_dims.
  rewrite andb_true_iff, valid_hopper_cluster_dimsb_spec, Nat.leb_le. tauto.
Qed.

Lemma cluster_size_pos : forall d,
  valid_hopper_cluster_dims d -> 1 <= cluster_size d.
Proof.
  intros [cx cy cz] (Hx & Hy & Hz & _). unfold cluster_size; cbn in *.
  nia.
Qed.

Lemma valid_portable_implies_hopper : forall d,
  valid_portable_cluster_dims d -> valid_hopper_cluster_dims d.
Proof. intros d [H _]. exact H. Qed.

Lemma linear_cta_rank_bound : forall d x y z,
  cta_coords_valid d x y z ->
  valid_cta_rank d (linear_cta_rank d x y z).
Proof.
  intros [cx cy cz] x y z (Hx & Hy & Hz).
  unfold valid_cta_rank, linear_cta_rank, cluster_size; cbn in *.
  assert (H1 : y + cy * z < cy * cz) by nia.
  nia.
Qed.

Lemma linear_cta_rank_injective : forall d x1 y1 z1 x2 y2 z2,
  cta_coords_valid d x1 y1 z1 ->
  cta_coords_valid d x2 y2 z2 ->
  linear_cta_rank d x1 y1 z1 = linear_cta_rank d x2 y2 z2 ->
  x1 = x2 /\ y1 = y2 /\ z1 = z2.
Proof.
  intros [cx cy cz] x1 y1 z1 x2 y2 z2 (Hx1 & Hy1 & Hz1) (Hx2 & Hy2 & Hz2) Heq.
  unfold linear_cta_rank in Heq; cbn in *.
  assert (Hx : x1 = x2).
  { assert (Hmod1 : (x1 + cx * (y1 + cy * z1)) mod cx = x1).
    { rewrite (Nat.mul_comm cx _), Nat.Div0.mod_add, Nat.mod_small; lia. }
    assert (Hmod2 : (x2 + cx * (y2 + cy * z2)) mod cx = x2).
    { rewrite (Nat.mul_comm cx _), Nat.Div0.mod_add, Nat.mod_small; lia. }
    congruence. }
  subst x2.
  assert (Hyz : y1 + cy * z1 = y2 + cy * z2) by nia.
  assert (Hy : y1 = y2).
  { assert (Hmod1 : (y1 + cy * z1) mod cy = y1).
    { rewrite (Nat.mul_comm cy _), Nat.Div0.mod_add, Nat.mod_small; lia. }
    assert (Hmod2 : (y2 + cy * z2) mod cy = y2).
    { rewrite (Nat.mul_comm cy _), Nat.Div0.mod_add, Nat.mod_small; lia. }
    congruence. }
  subst y2.
  assert (Hz : z1 = z2) by nia.
  auto.
Qed.

Lemma valid_cluster_gridb_spec : forall g d,
  valid_cluster_gridb g d = true <-> valid_cluster_grid g d.
Proof.
  intros g d. unfold valid_cluster_gridb, valid_cluster_grid.
  rewrite !andb_true_iff, valid_hopper_cluster_dimsb_spec, !Nat.leb_le, !Nat.eqb_eq. tauto.
Qed.

Lemma grid_total_divisible_by_cluster : forall g d,
  valid_cluster_grid g d ->
  grid_total_ctas g mod cluster_size d = 0.
Proof.
  intros [gx gy gz] [cx cy cz] ((Hx & Hy & Hz & _) & _ & _ & _ & Mx & My & Mz).
  unfold grid_total_ctas, cluster_size; cbn in *.
  pose proof (Nat.div_mod gx cx ltac:(lia)) as Ex.
  pose proof (Nat.div_mod gy cy ltac:(lia)) as Ey.
  pose proof (Nat.div_mod gz cz ltac:(lia)) as Ez.
  rewrite Mx, Nat.add_0_r in Ex.
  rewrite My, Nat.add_0_r in Ey.
  rewrite Mz, Nat.add_0_r in Ez.
  assert (Htot : gx * gy * gz = (gx / cx * (gy / cy) * (gz / cz)) * (cx * cy * cz)) by nia.
  rewrite Htot. apply Nat.Div0.mod_mul.
Qed.

(** * 2. Cross-CTA DSMEM Address Injectivity and Bounds *)

Lemma dsmem_addr_decode : forall smem_bytes r off,
  0 < smem_bytes ->
  off < smem_bytes ->
  dsmem_owner smem_bytes (dsmem_addr smem_bytes r off) = r /\
  dsmem_offset smem_bytes (dsmem_addr smem_bytes r off) = off.
Proof.
  intros S r off HS Hoff.
  unfold dsmem_owner, dsmem_offset, dsmem_addr. split.
  - rewrite Nat.add_comm, Nat.div_add by lia.
    rewrite Nat.div_small by exact Hoff. lia.
  - rewrite Nat.add_comm, Nat.Div0.mod_add, Nat.mod_small by exact Hoff. reflexivity.
Qed.

Theorem dsmem_addr_injective : forall smem_bytes r1 off1 r2 off2,
  0 < smem_bytes ->
  off1 < smem_bytes ->
  off2 < smem_bytes ->
  dsmem_addr smem_bytes r1 off1 = dsmem_addr smem_bytes r2 off2 ->
  r1 = r2 /\ off1 = off2.
Proof.
  intros S r1 off1 r2 off2 HS H1 H2 Heq.
  destruct (dsmem_addr_decode S r1 off1 HS H1) as [Or1 Of1].
  destruct (dsmem_addr_decode S r2 off2 HS H2) as [Or2 Of2].
  rewrite Heq in Or1, Of1. split; congruence.
Qed.

Lemma dsmem_addr_neq_of_diff_peer : forall smem_bytes r1 off1 r2 off2,
  0 < smem_bytes ->
  off1 < smem_bytes ->
  off2 < smem_bytes ->
  r1 <> r2 ->
  dsmem_addr smem_bytes r1 off1 <> dsmem_addr smem_bytes r2 off2.
Proof.
  intros S r1 off1 r2 off2 HS H1 H2 Hneq Heq.
  apply (dsmem_addr_injective S r1 off1 r2 off2 HS H1 H2) in Heq as [Hr _].
  contradiction.
Qed.

Lemma dsmem_addr_neq_of_diff_offset : forall smem_bytes r1 off1 r2 off2,
  0 < smem_bytes ->
  off1 < smem_bytes ->
  off2 < smem_bytes ->
  off1 <> off2 ->
  dsmem_addr smem_bytes r1 off1 <> dsmem_addr smem_bytes r2 off2.
Proof.
  intros S r1 off1 r2 off2 HS H1 H2 Hneq Heq.
  apply (dsmem_addr_injective S r1 off1 r2 off2 HS H1 H2) in Heq as [_ Ho].
  contradiction.
Qed.

Lemma dsmem_addr_bound : forall N smem_bytes r off,
  r < N ->
  off < smem_bytes ->
  dsmem_addr smem_bytes r off < N * smem_bytes.
Proof.
  intros N S r off Hr Hoff. unfold dsmem_addr. nia.
Qed.

Lemma dsmem_addr_local_eq : forall smem_bytes r off,
  dsmem_addr smem_bytes r off = local_dsmem_addr smem_bytes r off.
Proof. reflexivity. Qed.

(** * 3. Trace Decomposition and Phase Invariants *)

Definition op_write_val (op : dsmem_op) : option nat :=
  match op with
  | DsmemLocalStore _ v | DsmemRemoteStore _ _ v => Some v
  | _ => None
  end.

Lemma dsmem_steps_app : forall N SB st0 tr1 st1 tr2 st2,
  dsmem_steps N SB st0 tr1 st1 ->
  dsmem_steps N SB st1 tr2 st2 ->
  dsmem_steps N SB st0 (tr1 ++ tr2) st2.
Proof.
  intros N SB st0 tr1 st1 tr2 st2 H1 H2.
  induction H1; cbn; [exact H2|].
  econstructor; eauto.
Qed.

Lemma dsmem_steps_split : forall N SB st0 tr1 tr2 st2,
  dsmem_steps N SB st0 (tr1 ++ tr2) st2 ->
  exists st1, dsmem_steps N SB st0 tr1 st1 /\ dsmem_steps N SB st1 tr2 st2.
Proof.
  intros N SB st0 tr1. revert st0.
  induction tr1 as [|ev tr1 IH]; intros st0 tr2 st2 H; cbn in H.
  - exists st0. split; [constructor|exact H].
  - inversion H; subst.
    destruct (IH st1 tr2 st2 H5) as (st_mid & Hleft & Hright).
    exists st_mid. split; [econstructor; eauto|exact Hright].
Qed.

Lemma dsmem_steps_nth_split : forall N SB st0 tr st i ev,
  dsmem_steps N SB st0 tr st ->
  nth_error tr i = Some ev ->
  exists tr1 tr2 st1 st2,
    tr = tr1 ++ ev :: tr2 /\
    length tr1 = i /\
    dsmem_steps N SB st0 tr1 st1 /\
    dsmem_step N SB st1 ev st2 /\
    dsmem_steps N SB st2 tr2 st.
Proof.
  intros N SB st0 tr st i ev Hsteps. revert i ev.
  induction Hsteps; intros i ev0 Hnth.
  - destruct i; discriminate.
  - destruct i as [|i']; cbn in Hnth.
    + injection Hnth as ->.
      exists [], tr, st, st1. repeat split; try constructor; assumption.
    + destruct (IHHsteps i' ev0 Hnth) as (tr1 & tr2 & s1 & s2 & -> & Hlen & Hs1 & Hstep & Hs2).
      exists (ev :: tr1), tr2, s1, s2. repeat split; cbn; try lia; try assumption.
      econstructor; eauto.
Qed.

Definition phase_invariant (N : nat) (st : dsmem_state) : Prop :=
  (forall r, r < N ->
     ds_wait_phase st r <= ds_arr_phase st r /\
     ds_arr_phase st r <= S (ds_wait_phase st r)) /\
  (forall r1 r2, r1 < N -> r2 < N ->
     ds_wait_phase st r2 <= ds_arr_phase st r1).

Lemma phase_invariant_init : forall N m0,
  phase_invariant N (dsmem_init_state m0).
Proof.
  intros N m0. unfold phase_invariant, dsmem_init_state; cbn. split; intros; lia.
Qed.

Lemma phase_invariant_step : forall N SB st ev st',
  phase_invariant N st ->
  dsmem_step N SB st ev st' ->
  phase_invariant N st'.
Proof.
  intros N SB st ev st' [Hb Hord] Hstep.
  inversion Hstep; subst; cbn; try (split; assumption).
  - (* StepClusterArrive *)
    unfold phase_invariant, nat_upd; cbn. split.
    + intros q Hq. destruct (Nat.eqb_spec q r) as [->|Hne]; [lia|apply Hb, Hq].
    + intros r1 r2 Hr1 Hr2.
      specialize (Hord r1 r2 Hr1 Hr2).
      destruct (Nat.eqb_spec r1 r) as [->|Hne]; lia.
  - (* StepClusterWait *)
    unfold phase_invariant, nat_upd; cbn. split.
    + intros q Hq. destruct (Nat.eqb_spec q r) as [->|Hne]; [lia|apply Hb, Hq].
    + intros r1 r2 Hr1 Hr2.
      destruct (Nat.eqb_spec r2 r) as [->|Hne].
      * specialize (H1 r1 Hr1). lia.
      * apply Hord; assumption.
Qed.

Lemma phase_invariant_steps : forall N SB st0 tr st,
  phase_invariant N st0 ->
  dsmem_steps N SB st0 tr st ->
  phase_invariant N st.
Proof.
  intros N SB st0 tr st Hinv Hsteps.
  induction Hsteps; [exact Hinv|].
  apply IHHsteps. eapply phase_invariant_step; eauto.
Qed.

Lemma dsmem_step_phase_mono : forall N SB st ev st',
  dsmem_step N SB st ev st' ->
  (forall r, ds_arr_phase st r <= ds_arr_phase st' r) /\
  (forall r, ds_wait_phase st r <= ds_wait_phase st' r).
Proof.
  intros N SB st ev st' Hstep.
  inversion Hstep; subst; cbn; try (split; intro; lia);
  unfold nat_upd; split; intro q; destruct (Nat.eqb_spec q r) as [->|]; lia.
Qed.

Lemma dsmem_steps_phase_mono : forall N SB st0 tr st,
  dsmem_steps N SB st0 tr st ->
  (forall r, ds_arr_phase st0 r <= ds_arr_phase st r) /\
  (forall r, ds_wait_phase st0 r <= ds_wait_phase st r).
Proof.
  intros N SB st0 tr st Hsteps.
  induction Hsteps; [split; intro; lia|].
  destruct (dsmem_step_phase_mono _ _ _ _ _ H) as [Ha1 Hw1].
  destruct IHHsteps as [Ha2 Hw2].
  split; intro q; [specialize (Ha1 q); specialize (Ha2 q); lia|specialize (Hw1 q); specialize (Hw2 q); lia].
Qed.

Lemma dsmem_step_ev_phases : forall N SB st ev st',
  dsmem_step N SB st ev st' ->
  ev_cta ev < N /\
  ev_wait_phase ev = ds_wait_phase st (ev_cta ev) /\
  ev_arr_phase ev = ds_arr_phase st (ev_cta ev).
Proof.
  intros N SB st ev st' Hstep. inversion Hstep; subst; cbn; auto.
Qed.

(** Core ordering lemma: if event [e1]'s arrival phase is strictly less than [e2]'s
    wait phase, then in EVERY valid cluster execution trace, [e1] strictly precedes [e2]. *)
Lemma dsmem_steps_hb_order : forall N SB st0 tr st i j e1 e2,
  phase_invariant N st0 ->
  dsmem_steps N SB st0 tr st ->
  nth_error tr i = Some e1 ->
  nth_error tr j = Some e2 ->
  ev_arr_phase e1 < ev_wait_phase e2 ->
  i < j.
Proof.
  intros N SB st0 tr st i j e1 e2 Hinv0 Hsteps Hi Hj Hlt.
  destruct (Nat.lt_ge_cases i j) as [Hok|Hge]; [exact Hok|].
  exfalso.
  destruct (dsmem_steps_nth_split _ _ _ _ _ _ _ Hsteps Hj)
    as (tr1 & tr2 & sj1 & sj2 & Htr & Hlen1 & Hs1 & Hstep2 & Hs2).
  assert (Hinv_j : phase_invariant N sj1) by (eapply phase_invariant_steps; eauto).
  destruct (dsmem_step_ev_phases _ _ _ _ _ Hstep2) as (Hr2 & Hw2 & Ha2).
  destruct (Nat.eq_dec i j) as [Heq|Hne].
  - rewrite Heq in Hi. rewrite Hi in Hj. injection Hj as ->.
    destruct Hinv_j as [Hb _]. specialize (Hb (ev_cta e2) Hr2). lia.
  - assert (Hgt : j < i) by lia.
    rewrite Htr in Hi.
    rewrite nth_error_app2 in Hi by lia.
    replace (i - length tr1) with (S (i - S j)) in Hi by lia.
    cbn [nth_error] in Hi.
    destruct (dsmem_steps_nth_split _ _ _ _ _ _ _ Hs2 Hi)
      as (tr2a & tr2b & si1 & si2 & _ & _ & Hs2a & Hstep1 & _).
    destruct (dsmem_step_ev_phases _ _ _ _ _ Hstep1) as (Hr1 & _ & Ha1).
    destruct Hinv_j as [_ Hord].
    specialize (Hord (ev_cta e1) (ev_cta e2) Hr1 Hr2).
    destruct (dsmem_step_phase_mono _ _ _ _ _ Hstep2) as [Hma2 _].
    destruct (dsmem_steps_phase_mono _ _ _ _ _ Hs2a) as [Hma2a _].
    specialize (Hma2 (ev_cta e1)). specialize (Hma2a (ev_cta e1)).
    lia.
Qed.

(** * 4. Race-Freedom and Cross-CTA Barrier Visibility *)

(** A DSMEM access or remote mbarrier arrival occurs in a balanced phase when it is not
    placed between a split [ClusterBarrierArrive] and its matching [ClusterBarrierWait]. *)
Definition access_balanced (smem_bytes : nat) (e : dsmem_event) : Prop :=
  (op_accesses smem_bytes (ev_cta e) (ev_op e) <> [] \/ op_is_remote (ev_op e) = true) ->
  ev_arr_phase e = ev_wait_phase e.

(** Theorem 1: Phase-separated DSMEM accesses across CTAs are completely data-race-free
    under Hopper's cluster-barrier happens-before relation. *)
Theorem cluster_dsmem_phase_race_free : forall N SB m0 tr st,
  dsmem_steps N SB (dsmem_init_state m0) tr st ->
  (forall e, In e tr -> access_balanced SB e) ->
  (forall i j e1 e2,
     nth_error tr i = Some e1 ->
     nth_error tr j = Some e2 ->
     ev_cta e1 <> ev_cta e2 ->
     events_conflict SB e1 e2 ->
     ev_arr_phase e1 <> ev_arr_phase e2) ->
  trace_race_free SB tr.
Proof.
  intros N SB m0 tr st Hsteps Hbal Hsep i j e1 e2 Hlt Hi Hj Hconf.
  unfold cb_hb.
  destruct (Nat.eq_dec (ev_cta e1) (ev_cta e2)) as [Heq|Hne]; [left; exact Heq|].
  right.
  destruct Hconf as (addr & k1 & k2 & Ha1 & Ha2 & Hw).
  assert (Hbal1 : ev_arr_phase e1 = ev_wait_phase e1).
  { apply Hbal; [eapply nth_error_In; eauto|left; intro Hnil; rewrite Hnil in Ha1; exact Ha1]. }
  assert (Hbal2 : ev_arr_phase e2 = ev_wait_phase e2).
  { apply Hbal; [eapply nth_error_In; eauto|left; intro Hnil; rewrite Hnil in Ha2; exact Ha2]. }
  assert (Hdiff : ev_arr_phase e1 <> ev_arr_phase e2).
  { eapply Hsep; eauto. exists addr, k1, k2. auto. }
  apply Nat.lt_gt_cases in Hdiff as [Hok|Hgt].
  - lia.
  - exfalso.
    assert (Hjlt : j < i).
    { eapply dsmem_steps_hb_order; [apply phase_invariant_init|exact Hsteps|exact Hj|exact Hi|lia]. }
    lia.
Qed.

(** Memory frame lemmas for exact value tracking across traces. *)
Lemma dsmem_step_mem_frame : forall N SB st ev st' addr,
  dsmem_step N SB st ev st' ->
  ~ In (addr, AkWrite) (op_accesses SB (ev_cta ev) (ev_op ev)) ->
  ds_mem st' addr = ds_mem st addr.
Proof.
  intros N SB st ev st' addr Hstep Hnw.
  inversion Hstep; subst; cbn in *; try reflexivity;
  unfold mem_upd;
  (match goal with |- (if ?a =? ?b then _ else _) = _ =>
     destruct (Nat.eqb_spec a b) as [->|Hne]
   end; [exfalso; apply Hnw; auto 10 | reflexivity]).
Qed.

Lemma dsmem_steps_mem_frame : forall N SB st0 tr st addr,
  dsmem_steps N SB st0 tr st ->
  (forall e, In e tr -> ~ In (addr, AkWrite) (op_accesses SB (ev_cta e) (ev_op e))) ->
  ds_mem st addr = ds_mem st0 addr.
Proof.
  intros N SB st0 tr st addr Hsteps Hnw.
  induction Hsteps; [reflexivity|].
  rewrite IHHsteps.
  - eapply dsmem_step_mem_frame; [exact H|]. apply Hnw. left; reflexivity.
  - intros e Hin. apply Hnw. right; exact Hin.
Qed.

Lemma dsmem_step_write_effect : forall N SB st ev st' addr v,
  dsmem_step N SB st ev st' ->
  In (addr, AkWrite) (op_accesses SB (ev_cta ev) (ev_op ev)) ->
  op_write_val (ev_op ev) = Some v ->
  ds_mem st' addr = v.
Proof.
  intros N SB st ev st' addr v Hstep Ha Hv.
  inversion Hstep; subst; cbn in *; try discriminate;
  destruct Ha as [Ha|[]]; injection Ha as <-; injection Hv as <-;
  unfold mem_upd, dsmem_addr; rewrite Nat.eqb_refl; reflexivity.
Qed.

Lemma dsmem_step_add_remote_effect : forall N SB st ev st' peer peer_off local_off dst_off,
  dsmem_step N SB st ev st' ->
  ev_op ev = DsmemLocalAddRemote peer peer_off local_off dst_off ->
  ev_obs_val ev =
    Some (ds_mem st (dsmem_addr SB (ev_cta ev) local_off) +
          ds_mem st (dsmem_addr SB peer peer_off)) /\
  ds_mem st' (dsmem_addr SB (ev_cta ev) dst_off) =
    ds_mem st (dsmem_addr SB (ev_cta ev) local_off) +
    ds_mem st (dsmem_addr SB peer peer_off).
Proof.
  intros N SB st ev st' peer peer_off local_off dst_off Hstep Hop.
  inversion Hstep; subst; cbn in *; try discriminate.
  injection Hop as <- <- <- <-.
  split; [reflexivity|].
  unfold mem_upd; rewrite Nat.eqb_refl; reflexivity.
Qed.

Lemma dsmem_step_load_obs : forall N SB st ev st' addr v,
  dsmem_step N SB st ev st' ->
  op_accesses SB (ev_cta ev) (ev_op ev) = [(addr, AkRead)] ->
  ev_obs_val ev = Some v ->
  v = ds_mem st addr.
Proof.
  intros N SB st ev st' addr v Hstep Ha Hv.
  inversion Hstep; subst; cbn in *; try discriminate;
  injection Ha as <-; injection Hv as <-; reflexivity.
Qed.

(** General last-writer visibility lemma: if a write to [addr] with value [v] occurs at
    index [iw] and a read of [addr] occurs at index [ir] with [iw < ir], and no other write
    to [addr] occurs strictly between [iw] and [ir], then the read observes [v]. *)
Lemma dsmem_steps_no_intervening_write_obs : forall N SB st0 tr st iw ir ew er addr v v_obs,
  dsmem_steps N SB st0 tr st ->
  iw < ir ->
  nth_error tr iw = Some ew ->
  nth_error tr ir = Some er ->
  In (addr, AkWrite) (op_accesses SB (ev_cta ew) (ev_op ew)) ->
  op_write_val (ev_op ew) = Some v ->
  op_accesses SB (ev_cta er) (ev_op er) = [(addr, AkRead)] ->
  ev_obs_val er = Some v_obs ->
  (forall k ek, iw < k -> k < ir -> nth_error tr k = Some ek ->
     ~ In (addr, AkWrite) (op_accesses SB (ev_cta ek) (ev_op ek))) ->
  v_obs = v.
Proof.
  intros N SB st0 tr st iw ir ew er addr v v_obs Hsteps Hlt Hiw Hir Haw Hvw Har Hvr Hno.
  destruct (dsmem_steps_nth_split _ _ _ _ _ _ _ Hsteps Hiw)
    as (tr1 & tr2 & sw1 & sw2 & Htr & Hlen1 & _ & Hstepw & Hs2).
  assert (Hmemw : ds_mem sw2 addr = v) by (eapply dsmem_step_write_effect; eauto).
  rewrite Htr in Hir.
  rewrite nth_error_app2 in Hir by lia.
  replace (ir - length tr1) with (S (ir - S iw)) in Hir by lia.
  cbn [nth_error] in Hir.
  destruct (dsmem_steps_nth_split _ _ _ _ _ _ _ Hs2 Hir)
    as (tr_mid & tr_tail & sr1 & sr2 & Htr2 & Hlen_mid & Hsmid & Hstepr & _).
  assert (Hobs : v_obs = ds_mem sr1 addr) by (eapply dsmem_step_load_obs; eauto).
  assert (Hframe : ds_mem sr1 addr = ds_mem sw2 addr).
  { eapply dsmem_steps_mem_frame; [exact Hsmid|].
    intros ek Hin.
    destruct (In_nth_error _ _ Hin) as (idx & Hidx).
    assert (Hidx_lt : idx < length tr_mid) by (apply nth_error_Some; congruence).
    apply (Hno (S iw + idx) ek); try lia.
    rewrite Htr, Htr2.
    rewrite nth_error_app2 by lia.
    replace (S iw + idx - length tr1) with (S idx) by lia.
    cbn [nth_error].
    rewrite nth_error_app1 by exact Hidx_lt.
    exact Hidx. }
  congruence.
Qed.

(** Theorem 2: Cross-CTA DSMEM barrier visibility.
    If CTA [r'] writes [v] to its local SMEM at offset [off] in phase [p], and CTA [r]
    reads [(r', off)] via [DsmemRemoteLoad r' off] in phase [p + 1] (after [ClusterBarrierArrive]
    + [ClusterBarrierWait]), with no other write to [(r', off)] in phases [p] or [p + 1]
    (and balanced writes to [(r', off)]), then:
    1. The write strictly precedes the read and is ordered by cluster-barrier happens-before;
    2. The read observes the exact value [v]. *)
Theorem cluster_dsmem_barrier_visibility :
  forall N SB m0 tr st p r r' off v v_obs iw ir ew er,
    0 < SB ->
    dsmem_steps N SB (dsmem_init_state m0) tr st ->
    nth_error tr iw = Some ew ->
    nth_error tr ir = Some er ->
    (* ew is CTA r''s local store of v to off in phase p *)
    ev_cta ew = r' ->
    ev_op ew = DsmemLocalStore off v ->
    ev_wait_phase ew = p ->
    ev_arr_phase ew = p ->
    (* er is CTA r's remote load of (r', off) in phase p + 1 *)
    ev_cta er = r ->
    ev_op er = DsmemRemoteLoad r' off ->
    ev_wait_phase er = S p ->
    ev_arr_phase er = S p ->
    ev_obs_val er = Some v_obs ->
    (* Any other write to (r', off) is balanced and outside phases {p, p + 1} *)
    (forall k ek,
       nth_error tr k = Some ek ->
       In (dsmem_addr SB r' off, AkWrite) (op_accesses SB (ev_cta ek) (ev_op ek)) ->
       k <> iw ->
       ev_arr_phase ek = ev_wait_phase ek /\ (ev_arr_phase ek < p \/ S p < ev_arr_phase ek)) ->
    iw < ir /\ cb_hb ew er /\ v_obs = v.
Proof.
  intros N SB m0 tr st p r r' off v v_obs iw ir ew er HS Hsteps Hiw Hir
         Hctaw Hopw Hww Haw Hctar Hopr Hwr Har Hvr Huniq.
  assert (Hinv0 : phase_invariant N (dsmem_init_state m0)) by apply phase_invariant_init.
  assert (Hlt : iw < ir).
  { eapply dsmem_steps_hb_order; [exact Hinv0|exact Hsteps|exact Hiw|exact Hir|lia]. }
  assert (Hhb : cb_hb ew er) by (right; lia).
  assert (Hval : v_obs = v).
  { eapply dsmem_steps_no_intervening_write_obs;
      [exact Hsteps|exact Hlt|exact Hiw|exact Hir| | | |exact Hvr|].
    - rewrite Hctaw, Hopw. left; reflexivity.
    - rewrite Hopw. reflexivity.
    - rewrite Hopr. reflexivity.
    - intros k ek Hkiw Hkir Hk Hacc.
      assert (Hkne : k <> iw) by lia.
      destruct (Huniq k ek Hk Hacc Hkne) as [Hbal [Hbefore|Hafter]].
      + assert (Hklt : k < iw).
        { eapply dsmem_steps_hb_order; [exact Hinv0|exact Hsteps|exact Hk|exact Hiw|lia]. }
        lia.
      + assert (Hrlt : ir < k).
        { eapply dsmem_steps_hb_order; [exact Hinv0|exact Hsteps|exact Hir|exact Hk|lia]. }
        lia. }
  auto.
Qed.

(** * 5. Remote [st.shared::cluster] + Remote [mbarrier.arrive.shared::cluster] Disjoint-Slice Safety *)

Fixpoint count_mbar_arrives (peer m : nat) (tr : list dsmem_event) : nat :=
  match tr with
  | [] => 0
  | e :: rest =>
      (match ev_op e with
       | DsmemRemoteMbarArrive p m' => if (p =? peer) && (m' =? m) then 1 else 0
       | _ => 0
       end) + count_mbar_arrives peer m rest
  end.

Lemma dsmem_steps_mbar_arrivals : forall N SB st0 tr st peer m,
  dsmem_steps N SB st0 tr st ->
  ds_mbar_arrivals st peer m = ds_mbar_arrivals st0 peer m + count_mbar_arrives peer m tr.
Proof.
  intros N SB st0 tr st peer m Hsteps.
  induction Hsteps; cbn; [lia|].
  inversion H; subst; cbn in *; try lia.
  unfold mbar_upd in IHHsteps.
  repeat match goal with
  | |- context [?x =? ?y] => destruct (Nat.eqb_spec x y); subst; cbn in *
  | Hx : context [?x =? ?y] |- _ => destruct (Nat.eqb_spec x y); subst; cbn in *
  end; try contradiction; lia.
Qed.

(** Predicate capturing a phase of concurrent remote stores to disjoint slices of [peer_rank]'s
    SMEM, paired with remote [mbarrier.arrive.shared::cluster] notifications. *)
Definition disjoint_remote_store_event
    (peer_rank : nat) (slice_owner : nat -> nat) (e : dsmem_event) : Prop :=
  match ev_op e with
  | DsmemRemoteStore p off _ => p = peer_rank /\ slice_owner off = ev_cta e
  | DsmemRemoteMbarArrive p _ => p = peer_rank
  | _ => False
  end.

(** Theorem 3: Remote [st.shared::cluster] + remote [mbarrier.arrive.shared::cluster] safety
    when writers target disjoint slices of [peer_rank]'s SMEM. *)
Theorem cluster_dsmem_remote_store_disjoint_safe :
  forall N SB st0 tr st peer_rank slice_owner,
    0 < SB ->
    dsmem_steps N SB st0 tr st ->
    (forall e, In e tr -> disjoint_remote_store_event peer_rank slice_owner e) ->
    trace_race_free SB tr /\
    (forall iw ew off v,
       nth_error tr iw = Some ew ->
       ev_op ew = DsmemRemoteStore peer_rank off v ->
       (forall k ek, iw < k -> nth_error tr k = Some ek ->
          ~ In (dsmem_addr SB peer_rank off, AkWrite) (op_accesses SB (ev_cta ek) (ev_op ek))) ->
       ds_mem st (dsmem_addr SB peer_rank off) = v) /\
    (forall p m,
       ds_mbar_arrivals st p m =
       ds_mbar_arrivals st0 p m + count_mbar_arrives p m tr) /\
    (forall p m, p <> peer_rank ->
       ds_mbar_arrivals st p m = ds_mbar_arrivals st0 p m).
Proof.
  intros N SB st0 tr st peer_rank slice_owner HS Hsteps Hdisj.
  repeat split.
  - (* 1. Race-freedom: any two conflicting events must have the same slice owner = same CTA *)
    intros i j e1 e2 Hlt Hi Hj (addr & k1 & k2 & Ha1 & Ha2 & _).
    left.
    assert (Hd1 : disjoint_remote_store_event peer_rank slice_owner e1)
      by (apply Hdisj; eapply nth_error_In; eauto).
    assert (Hd2 : disjoint_remote_store_event peer_rank slice_owner e2)
      by (apply Hdisj; eapply nth_error_In; eauto).
    destruct (dsmem_steps_nth_split _ _ _ _ _ _ _ Hsteps Hi) as (_ & _ & s1a & s1b & _ & _ & _ & Hstep1 & _).
    destruct (dsmem_steps_nth_split _ _ _ _ _ _ _ Hsteps Hj) as (_ & _ & s2a & s2b & _ & _ & _ & Hstep2 & _).
    inversion Hstep1; subst; cbn in Hd1, Ha1; try contradiction; try destruct Ha1 as [Ha1|[]].
    inversion Hstep2; subst; cbn in Hd2, Ha2; try contradiction; try destruct Ha2 as [Ha2|[]].
    destruct Hd1 as [Hp1 Ho1]. destruct Hd2 as [Hp2 Ho2].
    injection Ha1 as Haddr1 _. injection Ha2 as Haddr2 _.
    assert (Heq_addr : dsmem_addr SB peer off = dsmem_addr SB peer0 off0) by congruence.
    apply (dsmem_addr_injective SB peer off peer0 off0 HS ltac:(assumption) ltac:(assumption)) in Heq_addr as [_ Hoff].
    cbn in *. congruence.
  - (* 2. Exact final slice value regardless of interleaving *)
    intros iw ew off v Hiw Hopw Hlast.
    destruct (dsmem_steps_nth_split _ _ _ _ _ _ _ Hsteps Hiw)
      as (tr1 & tr2 & sw1 & sw2 & Htr & Hlen1 & _ & Hstepw & Hs2).
    assert (Hmemw : ds_mem sw2 (dsmem_addr SB peer_rank off) = v).
    { eapply dsmem_step_write_effect; [exact Hstepw|rewrite Hopw; left; reflexivity|rewrite Hopw; reflexivity]. }
    rewrite <- Hmemw.
    eapply dsmem_steps_mem_frame; [exact Hs2|].
    intros ek Hin.
    destruct (In_nth_error _ _ Hin) as (idx & Hidx).
    apply (Hlast (S iw + idx) ek); [lia|].
    rewrite Htr, nth_error_app2 by lia.
    replace (S iw + idx - length tr1) with (S idx) by lia.
    exact Hidx.
  - (* 3. Exact remote mbarrier arrival counts *)
    intros p m. eapply dsmem_steps_mbar_arrivals; exact Hsteps.
  - (* 4. Non-target CTAs' mbarriers untouched *)
    intros p m Hnp.
    rewrite (dsmem_steps_mbar_arrivals _ _ _ _ _ p m Hsteps).
    assert (Hzero : count_mbar_arrives p m tr = 0).
    { clear Hsteps. induction tr as [|e rest IH]; [reflexivity|].
      cbn.
      assert (He : disjoint_remote_store_event peer_rank slice_owner e) by (apply Hdisj; left; reflexivity).
      assert (Hrest : count_mbar_arrives p m rest = 0) by (apply IH; intros x Hx; apply Hdisj; right; exact Hx).
      rewrite Hrest. unfold disjoint_remote_store_event in He.
      destruct (ev_op e); try lia.
      rewrite He. destruct (Nat.eqb_spec peer_rank p); [lia|cbn; lia]. }
    lia.
Qed.

(** * 6. Backward Compatibility with KCert's 2-CTA Cluster Specification *)

Definition dims_2cta : cluster_dims := mk_cluster_dims 2 1 1.
Definition dims_4cta : cluster_dims := mk_cluster_dims 4 1 1.
Definition dims_8cta : cluster_dims := mk_cluster_dims 8 1 1.
Definition dims_16cta : cluster_dims := mk_cluster_dims 16 1 1.

Lemma standard_hopper_dims_valid :
  valid_hopper_pow2_cluster_dims dims_2cta /\
  valid_portable_cluster_dims dims_2cta /\
  valid_hopper_pow2_cluster_dims dims_4cta /\
  valid_portable_cluster_dims dims_4cta /\
  valid_hopper_pow2_cluster_dims dims_8cta /\
  valid_portable_cluster_dims dims_8cta /\
  valid_hopper_pow2_cluster_dims dims_16cta /\
  ~ valid_portable_cluster_dims dims_16cta.
Proof.
  unfold valid_hopper_pow2_cluster_dims, valid_portable_cluster_dims,
         valid_hopper_cluster_dims, is_pow2_cluster_size, cluster_size,
         dims_2cta, dims_4cta, dims_8cta, dims_16cta; cbn.
  repeat split; try lia; try (intros [_ Hle]; lia); auto 10.
Qed.

(** Theorem 4: 2-CTA geometry and remote-arrival correspondence. *)
Theorem cluster_2cta_special_case :
  valid_hopper_cluster_dims dims_2cta /\
  valid_portable_cluster_dims dims_2cta /\
  cluster_size dims_2cta = 2 /\
  (forall r, valid_cta_rank dims_2cta r ->
     (r = 0 \/ r = 1) /\
     valid_cta_rank dims_2cta (1 - r) /\
     1 - r <> r /\
     (r + 1) mod cluster_size dims_2cta = 1 - r /\
     1 - (1 - r) = r) /\
  (forall (L : clayout) r off,
     0 < cl_S L ->
     valid_cta_rank dims_2cta r ->
     off < cl_S L ->
     dsmem_owner (cl_S L) (dsmem_addr (cl_S L) r off) = r /\
     dsmem_offset (cl_S L) (dsmem_addr (cl_S L) r off) = off /\
     dsmem_addr (cl_S L) r off < 2 * cl_S L /\
     length (all_roles L) = cluster_size dims_2cta * cl_n L) /\
  (forall SB st r off st',
     valid_cta_rank dims_2cta r ->
     dsmem_step (cluster_size dims_2cta) SB st
       (mk_dsmem_event r (DsmemRemoteMbarArrive (1 - r) off)
                       (ds_wait_phase st r) (ds_arr_phase st r) None)
       st' ->
     forall k m, k < 2 ->
       ds_mbar_arrivals st' k m =
       ra_effect (mk_ra_obs r off 1 (ds_mbar_arrivals st) (ds_mbar_arrivals st')) k m).
Proof.
  split; [unfold valid_hopper_cluster_dims, cluster_size, dims_2cta; cbn; lia|].
  split; [unfold valid_portable_cluster_dims, valid_hopper_cluster_dims, cluster_size, dims_2cta; cbn; lia|].
  split; [reflexivity|].
  split.
  - intros r Hr. unfold valid_cta_rank, cluster_size, dims_2cta in *; cbn in *.
    assert (r = 0 \/ r = 1) as [->| ->] by lia; cbn; repeat split; lia.
  - split.
    + intros L r off HS Hr Hoff.
      destruct (dsmem_addr_decode (cl_S L) r off HS Hoff) as [Ho Hf].
      unfold valid_cta_rank, cluster_size, dims_2cta, all_roles in *; cbn in *.
      rewrite length_seq.
      repeat split; try assumption; try reflexivity; unfold dsmem_addr; nia.
    + intros SB st r off st' Hr Hstep k m Hk.
      inversion Hstep; subst.
      unfold valid_cta_rank, cluster_size, dims_2cta in Hr; cbn in Hr.
      assert (r = 0 \/ r = 1) as [->| ->] by lia;
      assert (k = 0 \/ k = 1) as [->| ->] by lia;
      unfold mbar_upd, ra_effect; cbn;
      destruct (Nat.eqb_spec m off); cbn; lia.
Qed.
